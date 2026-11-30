import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108609__k10

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 28 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 16 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def f_U : BFn 7 := fun x : Fin 7 → Bool => (340282366841399597587110747206706003968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows_U : List ℕ := [9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 40, 48, 48, 48, 48, 56, 56, 56, 56, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 72, 80, 80, 80, 80, 88, 88, 88, 88, 96, 96, 96, 96, 96, 41, 73, 42, 74, 43, 75, 44, 76, 45, 77, 46, 78, 47, 79, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 41, 49, 97, 42, 50, 98, 43, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 41, 42, 44, 104, 49, 50, 52, 112, 57, 58, 60, 120, 73, 81, 97, 74, 82, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 73, 74, 76, 104, 81, 82, 84, 112, 89, 90, 92, 120, 97, 98, 100, 104, 112]
def xs_U : List ℕ := [0x2223c71c7111e38e3e667999e6660000e38e380071c71f333cccf333, 0x4445f81f8222fc0fc7879e1e78780000fc0fc0007e07e3c3cf0f3c3c, 0x8889ffe00444fff007f81fe07f800000fff000007ff803fc0ff03fc0, 0x11e1e49249f0f24924fffe0007ffe0f0f00000787800003fff0003fff, 0x21fe092492ff0492497ffffff80000ff0000007f8000003ffffffc000, 0x3f11124924ffffffffaaaaaaaaaabf000000007fffffffc0000000000, 0x3fffffffff8889249255555555555fffffffff8000000000000000000]
def pool_U : List ℕ := [0x884a1a4d431477, 0x1743c0a078204c1, 0x138100e4de204c0, 0x1904306c801fcbb, 0xb46d0fcd41cca0, 0xd0161749d200b6, 0xf4401bca02cc9e, 0x2a1507829871]
def NN_U : ℕ → ℕ
  | 2 => 0x6
  | 3 => 0x23
  | 4 => 0x74
  | 5 => 0x20f
  | 6 => 0x392
  | 7 => 0x1ff
  | 8 => 0x4c
  | 9 => 0x1
  | _ => 0
def HT_U : ℕ → ℕ
  | 2 => 0xbe5fcd5ab9ef396b9371425486014d112f51faff265299ab
  | 3 => 0xfad69d87f13ef7eddc976d0bce8ff17ab6b4db9cb2f64f75ad639de4ad1095dea642a26ca5e8eb2ba49f475fa36d8b41a22422d5990be2787cbb64b47bdc365e7a14dd9962a01a525e2f86635badd1b85a7995375530250f51ccd9ae49c070c943bed7db4056d0903f03b62030fc3a8f2ebc4e502c93ffcb1ff6eb48178c0fcd14ef83610984943c08de191d
  | 4 => 0xfeb9e22afe45ea5cfdeb2649fd6d7cdefd6aba60fd17d5e7f68a8587f53b3ab3f2224ac3e85ca5d1e5926700e4971d83e1d3dad9dd555712db14cc0bda7dce59d9ac8cf2d84ffe92d514af54d47960a5d41982ccd23d67b3d1589024cf12df34cda364c0c76bfc5bc09f6bb6c06fb566c064e884ba8ef3a8b92fd054b89d5f66b7830b1fb733e120b6cd42eab3fb1a3ab200c9e4af3ff87fac4ec87fa81dafc3a402472aa0b065839ef890af9dc9357b9d115c7095ab3f14947982f6941e3c77931b26389000e5808af6f5648a8b5d1c8a17da2d8928d0d087304899822527737fecfc8a7fe33b7c7cc795e17c9275e27c43269976e875c273ce1f5d729c633f6fabe30b6de141846c432f246b4381f9680cb8ac5fd9c5f35fac78b058c2f19f544ebaf2543f8fbf4e043be94cd3af6f4c367c8a4b03bb7946699b3146646fcd4650baec43cd0ec5428007b2416a815b40f644f840882ba43f4cbdfe3c18d60738621fa037bba4813759ee1334cacf90300fadd52adb8b4829b428f029a86d35293119ef23ef90d0233291d920fbb1ac201c83561fc846051dbca84b1d219d5e1755276214db89c314a12fb413a9cda50dd2ed4c0b74f874094824dc08fe1f4c07cc632e05f3390405e51b8d0013097d
  | 5 => 0xff8a18c5fe98daa3fdf06a98fdd90d92fda0bb9efd56e6fbfce8390bfc80f024fbefeb32fbecea72fb645823fb46387ffb33ce54fb1ab937fac1e0d6f7f09d9ef7946df1f6c23669f591b43ef51b3646f4217860f3bec4bff2eb987bf26255cdf26169d2f24488dcf1e6eda1f1860c90f0ffe95ff0eb94eff069d640f06385f7ef4273e8eef71dfeeeeb1452eea8f04bee6b805aee66897bee4ea623ee3a5473ee217347edfeaddbed3f4d75ed17eb4becb66173ec2de175ebc40528eb9519e0eb2ea256eaddc137eada908ceab6c103ea9575baea34d8f7ea2b56a6ea1e33b9e93d65dbe83bdb87e80ba9bde7b51c5ae7b43525e73bc7e1e6ff09cae6f6ee19e683ff5be6140722e610bef1e5aace4ee477662ae41f4593e40a61bce3d61d98e3892219e32a41b7e2d8a59ee21e566ae11a5948e0b603aadf7b6ecedf7ab560df5d9577decfe16bde1d83e3ddff4fa6dddc3f2addb0a949ddaa00f4dd555712dd45bc4cdc7a4792dc4e3984dbfb9278db04776cda2f7aacd9fbd70ed848fb0bd82cf745d7bf0aafd7943086d755c782d6fb3b27d644bf56d621a46bd5fc822cd553f2fbd41982ccd38c4326d355f467d3248470d2dfd28ed2a153d3d24036ffd199b44ed10f2380d0c0a41bd058c77fd013f33fcfeb3146ce97b3bece89674dce614ec7ce261e7cce1ab362cc6b9094cc338fa4cc20c3c0cbd329efcb8183fccb3f1ee6cab884a7ca506ee0c9672497c90462b9c8a9aa0bc76cd00cc65b91a7c5e9eb02c5a15475c585585ac57a4134c5257a81c4a605dcc47bd21ec41d738dc3d43559c2fbc7dbc277da6cc17e50e6c06fb566bf7b0639bf47d71cbf2f9174be30fbc6bdc6023abc644133bc282678bbfed0c3bbc7b03fbbad2ddfbb3ffdd8bb01ab0fb9ba9f07b89e67a7b83e9bedb7e4b284b71d25c5b6c6e796b6abd8cfb6a6a17ab67934a7b5bf3977b59e393bb56f7cddb55a9553b5502c39b4cd660ab3e4c9deb3c541dcb31bcfbcb31b0181b1b34430b1b21212b183ba91b182a0d7b17bad1bb101368ab07292a4af629361ae25d107ac551866ac2919d9abb925faab9aeb5dab79914cab6ccfcdab20b905ab20b1fdaae07cbeaa896d96aa872e60aa256880a9bd4f9ea8b9853ba83fd8d5a7963072a6955a94a30cc199a2e3a20fa0fa3dd0a0a31708a05521e7a04a8ab3a049c1159ff1806e9f3ad7ef9eeb26359de7583e9dde498f9d05ba829cf8975d9bfc67a09bb8c5fb9b01f0359a85bcfd9a756fdd9a64347e9a06a19c9a0201b8996d5c4e97cbb2b097ca6011977208fd9724b09896dfa03096362e109583a86894fd2a14944aa44993f1f757932831269286b0709257105691c98bdc9177f5cd9126c15490f8db4c90cacd5690045e828fbcc4cb8f8669208f34327c8e1d54258d8ff1d78d73f2fa8c9721f38c4d9b898ba01abb8b4aa6528b4089e08ae3cc3d8a3f8cdc8a0670ba8928d0d0890f13c188a3b192885cf6578848221b883621278826168c87bd070687a07d0385fe006385e25edc854aa1d98406cb16835b4dad833124eb8278caa482723b70824c8fc881eedce9812fa1e28111f9958103b89680863bcc7ebe1b517e3d84847e2baa637d9fa4d97d1a24ad7d11561c7bc99dbf7bb13ad37b227ad57aa1fa947a953f1e7a6b2d7c7a4000f57a1e9484792d3fb578994063778b6bf47698b0be765abec37610413f746029517455bff7741339a0735a6ccc734049ca73311f2871ac1983714dbaf26fd3d05c6fb180476f655e916ee4373b6e2768ad6d7cee286d59eb306ce912516c57ac106c3392d76af6616b6ad6b3346ac729926a5d170166ff2c43664aca09660d52c664ea1dab64da171264998a4763e0c18463a85af46249fe366238ed9a60e7dffd60c227565eef497a5eed39395ee1cfc15def2d2a5c6bbbbf5c62404c5bece9fa5bd72c555b5d1f945b030d5c5ad3bb845aa357ab5a3fb7a75918b06158a24c2f5833a5d35671bb0b54a888b1543f8fbf53385026532fe77952101d3d51d75fb750e00dc950d2d29050cabfd1506485f24f3d01cf4eb71bcd4da35aa74d9199764d66bc404b510e6f4b21eabc4afc34464ab42b1f4a94183e4a767bd34a1e8e9549e8cf56496f096f4963372e492a6fac468f9c9e4632b2c6459d56084599fcf54581ec6b454b877444b5a30944869dd24455c530437ebb18430870f6428428c842208c0b41b42eff415843f840d5d4e640b950783fc1a0273f861a133f73a3f83e5708b93e0b64df3d6d014c3c8c37753c0fb32e3bc4ca8739c76958397e5c24397de2ee38d8389238785ab9377db3843685cbe136829c67366e964c3652ae7a363ccc283613069a35f5cd6934d0c468344fe53a33ba14ad32a65117326c517031d17a2130abf7ca2f4dcaf82ee92af32dae76922d24cdbc2c130d922af12a922acb360c2aaf7a892a191d4c2a0608692969b28b295b2c3d2928890a2865e5c827817e652770238425713261256810f024ce8d532417b78d2415e2c7237f4ccb22fd66fb22dbfe7b2274232a223d0c482229eeef21eb90db21358b8c1ff271011f28f8a81f0348441eedcb951e8aef8b1e513c9c1de4d3151da329ec1d49aae11c4551d51bdf0be81b92b90d1af2837d1adbe3471ab0ad1c1aad358d1a3d11a41a3c88ac19cddabc198b873e18d28c231849f9d4179fb142178631d2178482ff1700812616f4d52016dbb91b16a83954166cd45d165fa1d114b45503139286e6133d9a2b12b883071145bf811100b4660fb4aa540f96b7dd0f0e258e0ef0cafb0d4d9ed40d2ba4c30caa277c0b8e91fc0b4c90d10b45e7130b1403e20aa17fe6099c0324095b59c2088a185b080e52af07e313f9073215e106aaf90e06725653061676a104db08fb03815aa00252bdb6020abb1201b0853001a721040170345d0129c5890122461f00602ede004721d3003e277c
  | 6 => 0xfffcc2abfff9072affc2ab7fffb2bc5fff60c81dff55b450ff2d1224ff0ca71cff0c2de6fe657984fe60d9a0fdb61f2cfdb03559fd0bfe7cfcd0eea3fc10e75ffbe0f972fbd1ff9cfbcb1720fba15192fb841861fb7ccc3ffade5fcbfac1e0d6faa7fad4fa9505f8fa87a252fa7bcf3bfa5f0f60fa42b319f9de3032f996100bf9485fa5f8a97c31f884647af86258ebf850cf3ff83e0d91f7def7d1f77e4e03f69ee860f63a42c2f529a53ef4dc15f0f47775ebf4544d19f41b9cb3f3e54108f3dcb17af365245cf33cc18af2d11237f2b318b4f288d227f1d2cae2f16f3a1af16be441f13ffaf5f0f8cceaf096107af07f758af03dc581f0030151efa76844ef9f61c8ef4276e8ef036b03eef7fd83eee50547eeb6d402ee9e64c4ee6548a2ee17e3c4ee107279edf430c0ed0fc95decf8e227ecabd5ececa6fa03ec84ee74ec523034ec043d82ebcdd88beb5ebd34eaff7d59ea5cd84be9a60285e9a42dbfe90d97c3e88bb1f3e86a4973e7b839e7e779dbd3e72283fde6ab67b0e69dabf3e6970122e64c839ee6272dfbe58e79cae580bbf9e562907ee4d959d0e4920256e491933ce4193a83e2d7f5d9e2920445e1f78ca4e1d39ccde1af7aece16d56e0e1550aa1e0866862dfcad3a4df8152bddf728130df627bc9df20799adf19d236de60d71bde4b452addd844ccdd962d8fdd555712dd2dfc3add2bc782dd12cdf7dccffcdddc93ee6fdc8ecc1edc832018dc6a0413dc36844cdbfb1f55db32a3cadab996abda995960da6f1927d8dcc8a0d8cbe523d8c1140fd8b497dfd846cdffd82fe432d802e5ced7e336b8d7bb3bc2d71ffed7d6d40a79d6870c68d60af16bd5835ddfd542f54cd526600ad49519ced3fe0b53d38c4326d3598269d3430f23d32a4e1fd2b9efbbd24036ffd2387274d20297bbd1b8c318d131cba0d124225cd11cdcf4d101ed52d0d4320bd0b683f8d0885980d02fcadecfdbd920cf95aa71cf2a4e1ccf0b475bcee836dfcebbeee9ce97b3bece614ec7ce186353cdd227bccd715ef1cd5a3139cd078a2dcc761058cc394406cc2b672acc00a14bcb9961f3cb881707cb07cec3caa9a1f1ca7bfa06c948f593c90fa598c81456ffc799060ac76cd00cc73ed028c72d9c20c726be71c6c345efc6b81081c6adfd6ac5bcc1e8c546b7e5c5342f99c5257a81c51863c2c4ce9fd2c47bd21ec38293abc3749285c32f069bc2e531f8c2a5ac03c10f14efc1070230c0f2a320c0d4837cc0c21951c0a90434c08fbd92c0502bd3bfbbf77cbfa3ab73bf79442ebf3c6ca9bf022f93bed804cfbe9e8f8fbd7ee89bbd3f8759bc161142bb60e5e7baf06d7ebad092f3ba731c4cb9afc35db9ab4bceb99f798db94d0fbcb8af2cb8b89e67a7b879e378b878c7c1b86c3dd9b7d2d3d9b797280eb7950e16b73a81bbb6f5e2b7b68e345cb68638e9b679dfecb63bc8c0b5be2ecab593398fb52997b9b4c2e031b4795f4fb4373b48b3f9cb57b3dcf120b3cb89bab3c89f70b3c541dcb3afbe44b39bd9b7b38cf8d8b31bcfbcb2cd9872b2c06b27b2a63648b25cce6ab244ac70b1bc2c72b1a79869b17bad1bb12364ddb0bced53b086fdeeb068db89b0450c00b023c0b7affde286afb9a1a3afac7eb6af80c2a4af130307ae7cc1a0ae65e24bae656510adcde157adca2684ad428022ad0ac878ad00614eacca12deacc879d4acaad728ac8d54c7ac853916aba2521faa8fb574aa03abb7a9f8d4dda9e0c453a9ba9e83a9ad9090a9646895a952bbd0a94a93a2a9176d16a8e575baa8b88cb4a806afa9a7d2df4ba7b7d084a7aca167a7ac16a0a786608da7032ff0a6e300b0a6c20e40a6bedec6a6a8a445a68ef0d9a6790e87a6444ea7a6320fc8a509b9cba509005da5079e88a4ebe074a48c2799a475cf5ca427c771a420780fa38d9aa3a36a8a27a33ef446a32e1c35a2e3a20fa2e29376a2d40749a2be09c7a28fb246a20d2e3fa208928fa1ce7c26a189dd75a17e8a59a0eb0f5da092c2699f8a220b9e2641409e263f059ddd340c9ddcbad69d3348b69d227b839ce4127f9c78c7829c4f4ff19bec74739bd30a539bafef689ae23df89ae1744f9ab186629a54a5519a424ac899da0e2f9964cb69991a8e2398e43f6498ddae3b98aebd22982f9ed097e8f0cb97ce81fc9727ff4b970528ff96e5e80e964eef1895a23e3c94ea6abf9453f9ec945225269417b24a93ef99c493bb8f2a93b4697993a8fe5f931840da92b0658991c1daa191af0ebd916174ec915678b490fd782390f8db4c9071e57a9046cfa48fa1d9f58f653b078e77f5348e64e0518e37f5088d85ed408cfb1b098c9721f38c8194348c1b4e478c0de7ea8be9dca48b710c9f8b1825a68b1299518b0df96d8b088c318a3f8cdc8a0a1d1b89c7c99d89abbe8a898bba86890ece8288863c3388768f758874baaf87de24b387c27431874225c58731177f8717fb7a870c9be386d2fb1286a916bc8684009d86114d4a85fe006385569bfe8509513684bddc718387d09083544d378243aafd823b37f881f28c3081d6c50b81b6717581b54d6681a882c9818d1bc08155fb3c81409d5980c8bc8080a429bd809260d5808ff60c807678f0803de3d07ff0ecb37fd2fa3c7f3abb2f7f2d0d5a7f2a6cc97e7feaaf7e2cb2a47dea5f267dd97e9f7d31640b7ce669db7cab70c27ca8d1bc7c4c81957c4ac5fd7c3a23cc7c34ec777bf80c8f7be509ba7b81e9887b4b84917b3ed5337b3a91037b2c84387b12686f7afdc7da7ae8e0507ade77367acbac457ab642e479d84583795419d079538cd979320e4178c65aba78a94c7e776e58407712058e7710ebd47709f81876ee569176ae98b27600dda1753c70a874920df3745705d67436f2d07413823c73f58fc57358877d734fa2e3723b999771e3636371b764d6716607e8715e887e714770f77108ff647107dc4970af0402705e43bd7015795d6e47d0386e261c626e154ff66dfadb0c6dcf386b6d247b6f6ce8f0436cd595746c2e728a6c292cd66c23a5916c084c346bd3e51a6b90edc96b827ae36b2a8c396afe233a6ad12e3b68e2f8266800a202678a0d436766b678671c38f466bf53f6668888cd65d9d1ea65d8d5b065cdf6a265889d71657fcb6b6561b7ac655778aa647971326375a33b62b8113862a774b66294057f6286e25a625d9a9d6237e57f61514029614710f86127d75360fee92260f8fe1060af77a6604bc25f601407fa600605866003bada5ff27f7b5ff02ef05fa5106c5f94ec995f20b8c35f0c5a4a5ed80dda5ea62aa95ea2cbdf5d7b8fd95d70efde5d63a3c55d2e29eb5cb2fb955c6deb2d5c6bbbbf5c4809d35c0259205c00478c5b690eb65b11f3655ad485b25a8b75115a3d1fd559f08c2b59d8ef46597a0e335868a7335814fb6d57f15ebe57bd29ca57780a455756c1be574a70685733307d56c12dba56b50c51568726495650498655f6156055e4e47d55b9bdb85592a97f554a6cdc5542abf754c27d79549f6fe553c72ee053c5647d5366841b5344e54f52c561685267d1be525a98ce5250f27252256cf051f3d7b251dbe686519e256250d8f14f505e639a5022dd15501316f04fcdd7d94f99d7db4f0c23cf4eb71bcd4e9d5ebe4e3b920a4dc46c244dae186b4d9199764d2ec8004c8a7be84c6917494c37d4dc4c13f4474b70a9d94b55c6064b4baf5c4ad8ecd64a94183e4a72df0f4995161348bf6fe8480715a147e7fa06477db2c0470bc70846a04492467d2e57465de6cf461486c9454b8774451938304455c530444447db44135c6443cbcf81432eb958432defd642a86faa4295fe4a428944ca425e2793423b1717420f813641deca4541d6b78641d5f6b241b42eff4184415141016dea40ad1171405a6a654048f98440238a1b3fce4bf23fc1a0273ed3f6223ebb8ab23e6fe8033e2e73be3e278b603db05a853c2c308e3c26fbbb3c1672e93c0f6c533be909c03bd674ea3bc022d43b6108603b4253f03b2a864a3aa397433a807c583a7b01243a6f2ee339e40af439a366fb39a1849d398157bd38ce94c738785ab937a91270373a648036dc05ef368de420363f15e735f88c3b35b6839835929587353fcb4434f3a98e34ac80143472823834482a763390207d330cdc2c32f68bab32e8362d32b41cd032775d4e3232346931e5f70d3103fcd330cd97dc30abf7ca3084ac68300c6e5e2ffe53312dda61e02dc5fc842d982f2a2d0881f82d04284c2c8d77402bd915062bcba7f92b9b9dc32ad3610d2ab5c2672a8a53d92a7868a829d91921296f0c8128fb1bc0287ade5127c738972791c396278e941c275ea62f2759682927088ce8270329fa2701c51e26e81b3326cee33226762afa2671f95a26507253255bdcef2509a86e24ce8d5324c6620f24701abe2417b78d23eaee4b23b248cc237d7827235812202347b78a228edddd21fa06bc21f3759321f08b4921ee547621acda2e217b34f721657752213d78ee20f8970c20eb6a9120aed5082091585920620681205a90e82031a2a81fce02a41fb2ea8c1ed145b21e4aab731e30972c1dc1f0d01d1f05471c9d73da1c0006081ba912311b25bf831b12001e1a4ea3a11a3c88ac1a1e116419cddabc19177f261902977a18d28c2318c69b2318b7a14d1849f9d4177aa7a91765aab4166e58c61610e9ff15f2d0ef158818d115600e771523af421521da7c151077b214d16a9114cb4ccc148b448013f95b4113e7f63013801adf1331a5a4131fe47312f5073d10df596c10b035b91091644b1034f05d102dc2d21022633b1004c6d00ff667ff0fcba7ba0facd9920f771a530f3f54ab0f0978370ef1822b0eb8baa90e55a2960e2f30870dbd6c100d51498a0d34d9c10ceb039d0be7dafc0bdf8fa10b8e91fc0b7ee5580b607e480b3e32990b30efac0b2ba1050b2847f20ad9d2710a977ef30a42e4000a3e441c0a14e8cf09de83d8099c0324098c56800955f189090d061508e253050896bbf308922987081273c507e7b0d007aed7080778cc12074279fc0672707406641fe306479b75054feb2405146510050dd3e70501eef50486e6ad0450585b03e553b60399afdc02ea051d021a827201b7f7d30164926f01070fba00c0a20900a2af92
  | 7 => 0xfffd79dbff0fa2b5fd375d68fcdcba69fb86d733fb650612fb44ce90fb20e07ffa8dea30fa7bcf3bfa3acb0cf9d6756ef91e6b75f89b2724f7b9ee38f6c042fcf65be2d4f650308ef63a42c2f59f5506f59ab956f58c9e29f510b120f368acd8f3267a22f296ccf0f2927344f159f2f1f061ac05f0440d5ff0189ed1f00aee49ef676419ef48bec6ee9e64c4ee8966b8ed1cdf14ececf127ece7b321ec96d7e0ec901016ec76662bebcdd88bebbe2be7eb7b1792eaea27e7ea5cd84bea54ad07e8d60282e781c08be73b2526e686e204e63d2000e5413584e4e89f7be48f9eeae3d8f66bdfe0c170dfcad3a4dfa00eb1dea4c018dea02034ddd844ccdd103537dad44c8cdab1fa3adab02574da9ec2aada5fb589da198f78d9a37411d987a639d9764128d8e8c2c5d5bc0dcad584b2f7d568ebd2d45ae347d424879cd3e3ed8ed2df9482d2c324b9d2794e95d2121176d16dda99d11cdcf4d0bf3aa4d04247e5d025c9ebcfdea85ccfd12ef8cf6cced0cf2a4e1ccee43c81ceddab58cea48f36ce709dfdce614ec7cd75fbc8cd07170acce64097ccc43508ca9c1edfca1531a5c9dea353c6f2dd67c6eaae44c64eed01c5cdc05ec464dd6ec3f3c481c3446a29c1945135c0502bd3c03645d1c00a1a38bfc09951bfa3ab73bf245b08be37c72ebd6d42cebd0c9900baf8dd3fbaae5fbbb9e29816b96afc77b8f3de73b8f36f59b85f5d34b6fd8517b68717e7b6399b7db6245b77b491b600b42cafc1b3cb89bab3a62ec1b38255b7b23a20e9b1e07b31b15c2388b0f5ca8caffde286aefb357dac254c1faae8e885aa67a4cdaa204d53a9883c27a7bb5e86a785d7a1a5e31939a585fe79a50de666a4aec497a427c771a3d99027a324788ca2e3a20fa2ba127fa222396ca1403f32a0c0eec7a047e1a89ffb3e109fe9f3249eddd6239e6b139d9e42e2dc9e263f059dbe2f2f9d9130cb9d7181b59cae49d49c76331c9c1557659b993c689b0fd9879ab4ab079a9dedcf9a2364cb998c5650991a8e2398ddae3b98d15a2098b8991c97d66ea297ce81fc9790e2b897470e1596c0169d96b26d599644cef5962825119568de4d9523f56e94999258947681dc9453f9ec93ef99c493db204b936072b99295d52a91b9b2279127acf0909619c09037ecee900a45038f689bb18f52499b8ed740908ebc08348e0d27eb8cfb1b098cbbe71d8cb5096e8c3c48678ad502e28ac27a968a200ae78a0a1d1b899202648924bc4e890ece828902dd8288768f758833f70087224744861e088f85c45b30854a427985078f2b84cab7a684907a9084664fcc845fbea3842cda8c82cdd25681a45c3f812a55f180ef30e4805eddf07f2dc48a7e6587d47e2cb2a47e1c7aa07e0712be7d31640b7d25730b7d2359137c1483e67b21848c7b20bae37af0ccf67a93ebe57a512b2e7959d4b779538cd9792a24b478ee03b6784eb62477eb1967778ff85277446f937735e3667709f818761548eb758c2d83750f0da173f42d4873f3b00d73ecb7af72991375728eac4b7256c4d170b12c0e6f91f6b46f871fda6f48e9806ea426e56e73c0b76d461b816d3a619d6c917aed6c714bad6c4d29c36c4acce86c1d3bd66c0759846bc05ac56a1a72966a041a5969aec30c68b5d60968b40143681dfd43681d6b47675cc723671241a6670cd55666795a5a63c7172463b48c3d63b48a02636b7f09636b05d361e7c95d60f8fe1060e37051607d2a64606fbf4c603fd15f5fe2f04e5f7a01c35f68592c5f20b8c35ef316665e6bf9385e3d081f5e29a5ba5d70aa9f5ce818505c74330b5c24504e5b79d7975b0af2d959e244e959e070235949da2758a68bd7568bc32056872649561729835452c8d05434d65954064031538ee9775314383d523b5abc52256cf0520fdf3151a99944514845f850a0e44e5063156f4fcdd7d94f56149a4e9d197f4e3a21a04e1487304e04da724e0305ac4d9199764d6c6fb04d2836d74cbf627c4ca646774c3761b94bd0345d4b1074cf4ae4e6fb4736cdc646cee856463274ba4604c3ed45cc2ecd457f37b044b8b7c64378aa2342bfaf0842772c134274b4d842371cb941b42eff4186578c413e2fb640d9cf8e40c8dc00408b08f34059f74240448de13fe457003f6690803f5fff573ed3f6223e54a5b73c8750673c7ca18e3c3ce3af3acabba53a2fd2bf39e550d339b954c739a1cd3936f452e536bf76ba36974a6135f9044c3589b3703560c53f34e7316d33b4675f338926093304a7fc32f68bab3290390632773b4031dd6bf6319697313110c5e030cd97dc308c6e37306223a9305f79382d8eecff2cf501752c533adb2b950c9a2b16e86e2af002a92ab225a32a1b99d528465c352827409a274b0d9c26df8b2626bc74eb26b622502687490d263dc2a3257e79ed25335b6924af03c0246658d7236dffec235812202309dad622ff3adb22f1eec222bc74e8229d6e27220ff48821fa06bc21f375932190a41d20ec58052099b0f92062d0af1fcb6ad21df6f2301d0655421ce50cbb1cd8bb651cc17b7a1bde94831b84605d1ad8b7d91ad0f6f41abfc2ec1953af7a18f4cf1818d3304c18b7a14d17f61cbb17e8e3cb178222af177aa7a9172c705f1637d2cf152822d81523af4213c9dd071335d23f131fe47311f7624611c61fd910e4110310d9fa591022633b10012a0c0e0543180d7645030d0bfdbd0c0b79540c0aee8d0bec31cc0ad9d27109de83d809d292d809a1a76107ec729007c96214079dcc33076441af074279fc06941086068fb8e705e8b56205d74481054feb24050dd3e703bcbebb033ea58201ba7b8b01a4bde6019db75000ef535d00d09eed00b8d1470031e240000ec755
  | 8 => 0xfb17fe68f7b9ee38f76bb6eef65be2d4f1235792f040709bedb58b92ec4abfe3e82bb91fe781c08be627fbf1e04e0de4dbc61dc7d1993985ca9c1edfc00a1a38ba9efc1db42cafc1b15c2388aa1de9e7a4330b159e770dc2946bf65593ef99c48087283c7e8229707959d4b77910a0b476841589758c2d83707733826f1687246b14497668b5d6096589890d646c212063b48a02609e24845e6bf9385d70aa9f5d64b99f59696b484eb3074b4cb0924149ee09a046b8a0ee43f3d2d143aac59d40af05e0407f17f3402236e23e7c4eb32e4421062e424c402dabb6442776145a2687490d2671bb4e260b756124af03c023b7f0b722fef59c2276634d21f375932108229420993dd619e113cd16d690f513c86c9d1335d23f131fe47312b681d4109ebfcc074279fc0572a1fd04ee4a54
  | 9 => 0xe781c08b
  | _ => 0
def PT_U : ℕ → ℕ
  | 2 => 0x142030013220000c20300172130021220000a213
  | 3 => 0x221300513430063212006321300636130067213004f212003a213003a2120013212004f6130034212002922000132130014330002034300542200010204000f210002c212005d21300342040073330005921300342130029223001c212001c213004f2130054223006a3400009212006434300092130002212
  | 4 => 0x111613000e34000f52040012204011221400013300006212001633000ef2140052a01001260401f521401e9a41013f321006f604001321300122210081304015a303011162401b710000bc34001c763001b1212018d2120098203005263001b7102018f212009820400f135400ef332019c34001a510201cb21301c421300f52210151212007733001aa21301a121301063300049214006e3030109304014061400c0212013821200272140197210003e30301002030035214009f321019d30301e9a42010810001fd22101d933000f52030138612007a33000f560401e9b40011d33000cb20301081020052a02020b34000cb20401e96130100221011b30301b71030025332009421200aa30301a5103008720301f521001783030013354019721401cb212007b21201d2304005430400cb22100872040069203017a10300c0213005f21201c7634006920401c7a02009822101fd20400a62130018b4001cb3540140214013230301fd203008f2130049614008722101c421201523300012203012a214002761401aa212006922100252140108103
  | 5 => 0x356323031a603001a20302db20402b9332005d10301d5104037220301852210058103005510302b331302b233202b133202af33202a734300872130315f01031a22102dda0202a0332029d343012e323012c3130147a520297343005c330037a100013834002903430258625003f2210375203018c205028a332002a10302883430315e200287332028533202833430281332027f332027d343001d103027a33200d9a0202773320276332030433002743430273332027234302a32030270332026f343036961502683430294212037aa02019d205026431302613310315e32011ca52025f343013c330033db5002f9313025934303596050258343025533102533310147b50024f3430248332024534302433320242343024033202dd102030a203023b343037a1030239343017d2150237321023533202313430088304022f313022c343001a221022b323017f350032e605018330302a53050224332011cb500220343021f3430333221021e3430315100021733201401040236221031da510213343021133202103320208204019d2040311330020c331010db2102371010208343020733202053320204313015a3500201332009060501ff34303752210251221037222102f4100001f20302ef10001f534301f333201ee332001db02010d10401ba62501e933202dc100010d721010810401e533202d533002db20301b433000fe104031510201d3323029720401d234302c910000df35001cd332013835001c834301c7332002ae4000f010401c2332001de4000e1104038a330014833001b433101e8b0200d910402f4103016f34002c9a0201a833201a633202ef10301a43320055a0201cf221019f3320237102019c332018c20302dd1030233323019933202dc10301953040080a3100bf10400cc204030a221018a332018732300cc205018532300b3340018434302db603037ae40028410002c910302972050172330018133202bf10300a71040177332018c2210043310016933203826050055b0201673320320340031540302db221016133201603320010303015d332015c33203592040083104008010401523130150332014f3430315400006a22102a322100863300114330013d330014232302841030280103013b33201393320136343036d313030833001333230359203016830302a3204005d104012a3320315500012532300581040382221005510401a7305026d2210315e30011833201163320148340011433202807020191304011033202db205010d321010c332026d2040294213022f330010a323025533001fc1000140f430237103010233200ff34300fc34301f210000fb343002a104016f30300d9b0201123300315f3000f634301e8100001d104033da5200ed332020822100eb33200ea343020d330017a313019d2030322330013233000db332010d10100da331001da0200d734300d433202c9e4000d133200ce313030b33001033300058a3101fc103036921500c0332031da52037a10400bc332017b20301f210300b53320058a4103592050140e3001e810302a53040058b31033db4300d9f430142330029322101e8a02009e343009d3310140e430097343018c605000434000df304031db50032e20500923430080a41017b205010d102013e2030081332007d31300793320077332007434300733430070331006e331006d34302aa3230080b41034d350006631300653320062343026d2030315103031540201401000147a510053343005234300d9e3000c43400050313004934302371000044332004333200423430249605004034302b12210315f20003c33202f41040038343019d22102dd70200d9e4302ef10402de330011ca510025332002432302dd10402dc1040385625001f33101081000055f43001831300163130014343001233200fe100017b204000f332000e3320140103021d60502c9104017b2210208203000534302bf1040297203038c332038a3130389332035b62500e1100038434300d91000058b41032e2030315502037f343037e332037d332001df4300801010371331037ab020004330010d10301081030366332036533200fe103013e22100ce330035534302a3205028410403523230280104034e3320055e30034c3130278104037220400f0103033d34300a620300e11030237b21033a3430339313033834300d91030058e43035922103363430055e430067212032d3430280a020329332026d2050328323010722102c9b0200cc203014c2210324331032233100bf103018330400801000168304001de3000cc221031f33202371040080b3102377210317332031433200aa2210312323030f332030e3430315503030c332030b331032e22103203030297221001de43030233202fc332005d10002f8332005810000551000373203037430502f033202ee34302e93320315e0102e7331018c20402e433202e1332033da510315f32020820501fc1040080103037220502d33320267303034630301f2104002a10002ca33202c833200a6221034a30501e8104034c330001d100032e2040084330
  | 6 => 0x1d1204011f10500e122100f4221011d105018d101012d20600a5a3100cd31200894000112221018f354009ee4000ec33001a91020160f410160503003010401c0a4100a510000e4212004b70301a2102018d332018c343002c10400fdb32018b34301a2f54007d2060160502019df430083330018735400233400033340003a3400028104018634301853430192221002510400895000020a1000cd2020182354010710500c82210181343017f3430020104017e34300422210170b020089e40017d343009ef4001f5100017c343017a34200ee22100fd10501c410300af313002c70300fd732017934300a9330018820501c0a3101783430068206017632401c010300f5105018820300171040174343000d340001d3400173314018d102017234300a93400160e3000101040160402000bb5100a5b3100de330000b104009b33001c0e54003c2210089f0201a6221016e31400993400189a030089f40003833001dc100016c343011fa41004410000233300160e2101d41000168354000bb21019f306018da2101a91030192204018b3210091340019de3001a2103011fa510160f3201604010162343002571001f51040160321017c302015f34300093300064a02011fb41003a33001c0a510160504017d32000a5a210170f54015b32401f5a020083340015735401a2e5401d4a020107a41001d3300154354019de4300cb10500b3b3201513540143101014f34200c310500d73400174221014c354014a3410149354014833200abb320107a51014535400201000143332000bb41014234301dc10401403430138a51004e31200a5b32014a3300107b41018d10301487010189103013b3430137b01013a35401d410401dca02016010101373320160f43013534200b3105002d305013431400b373201882040133343007a32001323410065221013132401303410138b51012c35400ab10500ab73200f63020129332003532101283540127343006ba6200a5105012635400a5732011da510124343019d100017a3130148102009e1040143102009e403017930201c4104011c3430170e40016b35001c0104018db3101fd3020160f10011a3430025b10011834101371020117354011635401153420114343011db5100722210111343009c206010e342009ef30010d35401f720400ab701007e7030170e54003630301291020089104003a313010834301926060160f4000894030105343006bb60019df01003e3300104343018da410194221007e1050103354015635000ff341011120201a910400f922101d833000fe34300d532000fd33200f222100fc35401437010160102004721200fa31400d233000f935401a2104001120200f6343019d103000b10000c430200f4324019733001ad202005330300f334300b3701000833200f23540089f30009322100f135400f0343006a7030019303007d20400ee35400ed34301c0b3100ec354008c36000993300160e4300a5a51017710000ea34300e9324006a10500e831400052210160e40014810301fb343000ba2100e634101c0b210143103019df020064105018db4100e434300f722100e335400e23240170100011fb5101f4321009e50300de35401f333200dd343002f302000c30300fd10201f8221013810100db342013710300da343018db51018d10400123130044b320025310009ef02007a212018910400d734200d3305012830300d5343018da310028a4100d23540012221013131300d034300cf34300ce31400cd3430129103011030400c63200050350016e34001d4e500001313018da51009f2210107b51008950300c6343004b10500c434300c2324001010100441050043105011d101002e22100447320025100000b10100c3b020177104007d203003333001551000025b3200b73540160f3001cd32100b631401a9100005f3300170104011fe54011131201da60601c0b410020b32019d40400b3332015b34001882210030105004ba0300af324002c10501e531301a42210010b0100ab33200aa34100a9342002810501fa20200af2210138100019d4000021221016040000a533200251050138b4101c010000fd103002573200a13430010b32009f354009d314015e2210163104009b354009e50400201050107e540099341000bb3200207320160103009635400f43130001303002ca03000e3400089f0100b3102011c212019d500003e340014f221019022100ee31300fd70101551040017105009334201da22100d7330009234300913410090343011f100011d10000dc204008f343019de400010105011db4100ab1020010732008b35401c0a21008a34301637030032221000b1050148104000a105013e22100a51020086343000b732008950400aba01018820601a21000143104006032100833410082343008034301343400010100014a340009ef430185210013810400d731300b3a010137104007b343007a3430160e32007934301152210077343006da61007534301071000064b0200c0204019df40015c221003f30201f510500c2340013133000723540160f20006d3030192205012910401b7330006d354007d205006c343012d22101ec1050089f43013134001ac340011f104018d10000663430062340011d1040065324019de0100633430061343012d2040060343016f340005f314018334300b310300fda01012d205016232000a422101dc10501604040017a41007ea03008f32101a832001d4105017b33201de22101ad32100ab1030068205005535401d0105005335401c4b32005234300513430107104013433000a5103007932001e53030017a51004f3140160f21004e34301c0b32004d3420192203009ee30004a34300493430017b4100473430160e2000fd104004433200e22210064f540170a02019de020020710003f3430061212009c204008e22100a5a41006aa03003d35400c2330009ee0200cb100003c324003b341003a342009ee4300e934001c410501371000038354003735400c310001c473200e93300036354003534301c0105005e34001c07320033341003234200313540089e30002f343002e35401a9b3200251010028a5101c4100002b3430160e1001a2b320089e02009c203018b3200029343007e103016010000903200027354015b330004410200253320044f54013f305015a343002332400c3a0201042210089e430028b5101683030020332001f3540117330000633001a9105001d342001c35401a97320000303001b354001935401a2105019d10401a2732009e100019d40300cb10401e7302006a1030140312006d313013d3320192206001435400c310400123540064e40005b35000113430010332018db32009c2050125305000d314000c35400d020201ac330000b332002510200fc330005e330000932401e22020008354000735400ea20200063540005354000ba310020102019df300004354000334200023540001354000035401897030064e540160e3100ff20400b310401fd3430129100008910001fc343018d10501605000189105018d73201fa34301f834301f734100ab1040143a0101f43430160e4101f335401f231401f1354001010200a510401d8340011030300441030160f31000b10201ee343009e103000bf5401ea35401e934301e734300e620401e635401e535401e43240027221018db2101e33430044e5401e2343017710501e033400a5b4101de343000e30301db34300e8340003131300641000017b51019d50301d834201d734301f5b0201d63430170105016f3300160e42006ba6100682040028101009ee01008910301cf32401333200160b21006233001d4b0200ce330002510301ce324017a22100f332101cd34301b3320007e10401cc324001f330018733001ca30501cb34300a5b210138a41009133001e6303002010301153130160f42010260601f9221009c221016e3300148a01005f34000ce34000a5b51016435001dcb0201631050148b3201c43320089e01016010401ab6260143b3201607210160403004310001c0332001010300023030031221006a10400e8330000b10301ba3050137b3201bc3540155105011da41000ba5101b933401b734200641040017e54011a30201cd310000733000e160600f2313009ef010163a03009e40400cf321014810501b334301463500002313007d22100c3e500148732000be54014310500a72210129b32014373201ae34101ad34301ac341002810001aa35401a933201c410201a2f43013810501a834300fd10100e931301371050028b41009e400012f2210160501013773201a233201c010201a134301c0f54019e343000d3300048221000bb31019d50401c0b5100b934301cd320004b1040068203009230200f33200044104004310400c860601973540089404012910500682210129732000ba41012d2030195343009e50001933430017100
  | 7 => 0x48e65003c102003cb21001c3500002501000cf010005f1000345020031b43003c343002e10000262210048b4100223030042104002eb43004272100061050005104003b30600403030027101002aa510027a020048a510002e500033340000240000391010031106001c34300303600002f010031743003a3430010b120034f5200345040005e200039b020019323002e1060039343003c103002e74300345030002104001c34000413400042000003333000317010005e43001b6070027b43000c4050004221003a103003c321002a106000c400002822100057100039103004a10500344030048b6100271060002e4300153430027743000a330004810500363650005405003f202000c5000024106001b2210034e320048b3100055000039a31000ce50001e34000103120013a01003c1040034f43004a7040005f3200344020034b01000d33200353540004207002770200343320034505000a343004135000453500042105003ca5100024050002e01000cf020009332000cf50003a1040002f320048b5100391040005b1000344000042710001135000341020034f54003aa51003170200033320033325000a350004634000493300024a51004810000311020027a01001010200292210034f20002e1020042720003134300413300024a61000d3300039b410042b210024b51002e343000ce01002ea41002d3520010b020005e42002c3650013b430039a510010b43002aa6100311030005e5200341030007221003c105000531000271020005f42002e103002ef650002e3100293520001221002ab61004b3030002e42002734300082210034e540013106004634300137430005f2100101060026365003cb5100107430048a31004b3040002101000c1050002e520039b51000c40400051000013702003a10500101000005e530002f420015221003236000137010039b6100391050005b320042321002236500113300039a41001d202003cb310034e300010b310005f530027103000cf40003ab51001222100067040002b010039a61003c721003cb610002e53003c7200006106000510500311040021351000573200054040002b32003f3310020325003f203002e104003ab31002ea6100363400002f20002e721001f3540002f5300345000004205001e365000a340003ab61002ee65001d3540002105001c325003e3230002732000240400193300034f0100162210024b61000c50400193540005502004210100021000002e51002a101002eb410005f500048b43000cf03000320300341040034f300042b100002f50001e303003910000271040034f500027721002ea51003335000055010002e30003ca41004a10600025020048106003cb2000442210002f310005f52004874300055040005e40003ca210005503004534000024010042b4300163650034e2000153250031a010024e650034e430002e41004aa0400101010042100003aa41000250000372210013343001235200113520002f520002504003e221002a1000013a0200103430005e3000421060002503002ab510042743000d3540031105002f221000c505000a3520005403002eb61003cb41002e10500344050034100002d221000935400241000002f3000182050005e3200131030005101002eb310005e2100083650034f320010103003c3200005f4300054020007354000540000024030002f510005332003ab41000cf540005e500005505003ca31002a105000335400363430002e3200271050002f21003a1020010a31000d221003c1000002f4300024020004206002eb51000d3310002332003d106003cb43003533200025050024105003aa31002e7200001325002eb21000035400051020005f5400202210034e0100033210003202000f221003ab020006a040009331003c10600131040002f41003c743004b365003ab4300101040034e400010712000ce4000021020039b430002f5400493540048b020005f3100483430005401000ce0200033310027b210048a41000ce03000ce54003a1060034e420046365003a743003910600453520039743004030400443650005e410042102003a1000034e520010b410042b20004533000061040005103002ea2100093300034f42002eb2000433650048103002e32100423430048f65002b3060041325001d203000420300223400005f300039b310002e200005e54003ca61002c3430010a5100277010040365002ea310005f200034f40000c1000031a020005f410034e5300021030010612003f3540005e100034b320005f510042103004231000293430005e310002e540034f530027321003aa6100212050002e2100263430010b51003e3540005e5100341050034732003440400131050010b6100101050002f40002e1010042320004810400042040010a410048a61002e320000c104001c330002c221004633000363300005f40004322100113400034e500002e400010a61
  | 8 => 0xe5200001040000e2100007210000e650000e600000e310000f520000f6200000000000e420000e6200005010000f20000010500007100000e5400007200000b2100004060000f430000e50000040000003210000e410000e5300001010000e630000f530000b100000f320000f500000e640000b430000f300000f6400001000000f600000106000074300004050000e6100005030000f4100004010000e5100005020000e400000f6300005050000e20000050400004040000f610000f400000e4300001020000f310000e320000b200000f5400004030000f10000034300005060000e300000e100000f510000f21000010300003100000f65000050000003200000f420000402
  | _ => 0
def Z_U (s : ℕ) := bar 113 (Sgen 113 9 xs_U PT_U) NN_U (idxGen NN_U HT_U) id pool_U s
theorem z_U_0 : span (Z_U 0) 0 0 = true := rfl
theorem z_U_1 : span (Z_U 1) 0 0 = true := rfl
theorem h_U_2_0 : span (Z_U 2) 6 0 = true := by decide +kernel
theorem z_U_2 : span (Z_U 2) 6 0 = true := h_U_2_0
theorem h_U_3_0 : span (Z_U 3) 12 0 = true := by decide +kernel
theorem h_U_3_12 : span (Z_U 3) 12 12 = true := by decide +kernel
theorem h_U_3_24 : span (Z_U 3) 11 24 = true := by decide +kernel
theorem z_U_3 : span (Z_U 3) 35 0 = true := (@span_join (Z_U 3) 12 0 23 h_U_3_0 (@span_join (Z_U 3) 12 12 11 h_U_3_12 h_U_3_24))
theorem h_U_4_0 : span (Z_U 4) 12 0 = true := by decide +kernel
theorem h_U_4_12 : span (Z_U 4) 12 12 = true := by decide +kernel
theorem h_U_4_24 : span (Z_U 4) 12 24 = true := by decide +kernel
theorem h_U_4_36 : span (Z_U 4) 12 36 = true := by decide +kernel
theorem h_U_4_48 : span (Z_U 4) 12 48 = true := by decide +kernel
theorem h_U_4_60 : span (Z_U 4) 12 60 = true := by decide +kernel
theorem h_U_4_72 : span (Z_U 4) 12 72 = true := by decide +kernel
theorem h_U_4_84 : span (Z_U 4) 12 84 = true := by decide +kernel
theorem h_U_4_96 : span (Z_U 4) 12 96 = true := by decide +kernel
theorem h_U_4_108 : span (Z_U 4) 8 108 = true := by decide +kernel
theorem z_U_4 : span (Z_U 4) 116 0 = true := (@span_join (Z_U 4) 60 0 56 (@span_join (Z_U 4) 24 0 36 (@span_join (Z_U 4) 12 0 12 h_U_4_0 h_U_4_12) (@span_join (Z_U 4) 12 24 24 h_U_4_24 (@span_join (Z_U 4) 12 36 12 h_U_4_36 h_U_4_48))) (@span_join (Z_U 4) 24 60 32 (@span_join (Z_U 4) 12 60 12 h_U_4_60 h_U_4_72) (@span_join (Z_U 4) 12 84 20 h_U_4_84 (@span_join (Z_U 4) 12 96 8 h_U_4_96 h_U_4_108))))
theorem h_U_5_0 : span (Z_U 5) 12 0 = true := by decide +kernel
theorem h_U_5_12 : span (Z_U 5) 12 12 = true := by decide +kernel
theorem h_U_5_24 : span (Z_U 5) 12 24 = true := by decide +kernel
theorem h_U_5_36 : span (Z_U 5) 12 36 = true := by decide +kernel
theorem h_U_5_48 : span (Z_U 5) 12 48 = true := by decide +kernel
theorem h_U_5_60 : span (Z_U 5) 12 60 = true := by decide +kernel
theorem h_U_5_72 : span (Z_U 5) 12 72 = true := by decide +kernel
theorem h_U_5_84 : span (Z_U 5) 12 84 = true := by decide +kernel
theorem h_U_5_96 : span (Z_U 5) 12 96 = true := by decide +kernel
theorem h_U_5_108 : span (Z_U 5) 12 108 = true := by decide +kernel
theorem h_U_5_120 : span (Z_U 5) 12 120 = true := by decide +kernel
theorem h_U_5_132 : span (Z_U 5) 12 132 = true := by decide +kernel
theorem h_U_5_144 : span (Z_U 5) 12 144 = true := by decide +kernel
theorem h_U_5_156 : span (Z_U 5) 12 156 = true := by decide +kernel
theorem h_U_5_168 : span (Z_U 5) 12 168 = true := by decide +kernel
theorem h_U_5_180 : span (Z_U 5) 12 180 = true := by decide +kernel
theorem h_U_5_192 : span (Z_U 5) 12 192 = true := by decide +kernel
theorem h_U_5_204 : span (Z_U 5) 12 204 = true := by decide +kernel
theorem h_U_5_216 : span (Z_U 5) 12 216 = true := by decide +kernel
theorem h_U_5_228 : span (Z_U 5) 12 228 = true := by decide +kernel
theorem h_U_5_240 : span (Z_U 5) 12 240 = true := by decide +kernel
theorem h_U_5_252 : span (Z_U 5) 12 252 = true := by decide +kernel
theorem h_U_5_264 : span (Z_U 5) 12 264 = true := by decide +kernel
theorem h_U_5_276 : span (Z_U 5) 12 276 = true := by decide +kernel
theorem h_U_5_288 : span (Z_U 5) 12 288 = true := by decide +kernel
theorem h_U_5_300 : span (Z_U 5) 12 300 = true := by decide +kernel
theorem h_U_5_312 : span (Z_U 5) 12 312 = true := by decide +kernel
theorem h_U_5_324 : span (Z_U 5) 12 324 = true := by decide +kernel
theorem h_U_5_336 : span (Z_U 5) 12 336 = true := by decide +kernel
theorem h_U_5_348 : span (Z_U 5) 12 348 = true := by decide +kernel
theorem h_U_5_360 : span (Z_U 5) 12 360 = true := by decide +kernel
theorem h_U_5_372 : span (Z_U 5) 12 372 = true := by decide +kernel
theorem h_U_5_384 : span (Z_U 5) 12 384 = true := by decide +kernel
theorem h_U_5_396 : span (Z_U 5) 12 396 = true := by decide +kernel
theorem h_U_5_408 : span (Z_U 5) 12 408 = true := by decide +kernel
theorem h_U_5_420 : span (Z_U 5) 12 420 = true := by decide +kernel
theorem h_U_5_432 : span (Z_U 5) 12 432 = true := by decide +kernel
theorem h_U_5_444 : span (Z_U 5) 12 444 = true := by decide +kernel
theorem h_U_5_456 : span (Z_U 5) 12 456 = true := by decide +kernel
theorem h_U_5_468 : span (Z_U 5) 12 468 = true := by decide +kernel
theorem h_U_5_480 : span (Z_U 5) 12 480 = true := by decide +kernel
theorem h_U_5_492 : span (Z_U 5) 12 492 = true := by decide +kernel
theorem h_U_5_504 : span (Z_U 5) 12 504 = true := by decide +kernel
theorem h_U_5_516 : span (Z_U 5) 11 516 = true := by decide +kernel
theorem z_U_5 : span (Z_U 5) 527 0 = true := (@span_join (Z_U 5) 264 0 263 (@span_join (Z_U 5) 132 0 132 (@span_join (Z_U 5) 60 0 72 (@span_join (Z_U 5) 24 0 36 (@span_join (Z_U 5) 12 0 12 h_U_5_0 h_U_5_12) (@span_join (Z_U 5) 12 24 24 h_U_5_24 (@span_join (Z_U 5) 12 36 12 h_U_5_36 h_U_5_48))) (@span_join (Z_U 5) 36 60 36 (@span_join (Z_U 5) 12 60 24 h_U_5_60 (@span_join (Z_U 5) 12 72 12 h_U_5_72 h_U_5_84)) (@span_join (Z_U 5) 12 96 24 h_U_5_96 (@span_join (Z_U 5) 12 108 12 h_U_5_108 h_U_5_120)))) (@span_join (Z_U 5) 60 132 72 (@span_join (Z_U 5) 24 132 36 (@span_join (Z_U 5) 12 132 12 h_U_5_132 h_U_5_144) (@span_join (Z_U 5) 12 156 24 h_U_5_156 (@span_join (Z_U 5) 12 168 12 h_U_5_168 h_U_5_180))) (@span_join (Z_U 5) 36 192 36 (@span_join (Z_U 5) 12 192 24 h_U_5_192 (@span_join (Z_U 5) 12 204 12 h_U_5_204 h_U_5_216)) (@span_join (Z_U 5) 12 228 24 h_U_5_228 (@span_join (Z_U 5) 12 240 12 h_U_5_240 h_U_5_252))))) (@span_join (Z_U 5) 132 264 131 (@span_join (Z_U 5) 60 264 72 (@span_join (Z_U 5) 24 264 36 (@span_join (Z_U 5) 12 264 12 h_U_5_264 h_U_5_276) (@span_join (Z_U 5) 12 288 24 h_U_5_288 (@span_join (Z_U 5) 12 300 12 h_U_5_300 h_U_5_312))) (@span_join (Z_U 5) 36 324 36 (@span_join (Z_U 5) 12 324 24 h_U_5_324 (@span_join (Z_U 5) 12 336 12 h_U_5_336 h_U_5_348)) (@span_join (Z_U 5) 12 360 24 h_U_5_360 (@span_join (Z_U 5) 12 372 12 h_U_5_372 h_U_5_384)))) (@span_join (Z_U 5) 60 396 71 (@span_join (Z_U 5) 24 396 36 (@span_join (Z_U 5) 12 396 12 h_U_5_396 h_U_5_408) (@span_join (Z_U 5) 12 420 24 h_U_5_420 (@span_join (Z_U 5) 12 432 12 h_U_5_432 h_U_5_444))) (@span_join (Z_U 5) 36 456 35 (@span_join (Z_U 5) 12 456 24 h_U_5_456 (@span_join (Z_U 5) 12 468 12 h_U_5_468 h_U_5_480)) (@span_join (Z_U 5) 12 492 23 h_U_5_492 (@span_join (Z_U 5) 12 504 11 h_U_5_504 h_U_5_516))))))
theorem h_U_6_0 : span (Z_U 6) 12 0 = true := by decide +kernel
theorem h_U_6_12 : span (Z_U 6) 12 12 = true := by decide +kernel
theorem h_U_6_24 : span (Z_U 6) 12 24 = true := by decide +kernel
theorem h_U_6_36 : span (Z_U 6) 12 36 = true := by decide +kernel
theorem h_U_6_48 : span (Z_U 6) 12 48 = true := by decide +kernel
theorem h_U_6_60 : span (Z_U 6) 12 60 = true := by decide +kernel
theorem h_U_6_72 : span (Z_U 6) 12 72 = true := by decide +kernel
theorem h_U_6_84 : span (Z_U 6) 12 84 = true := by decide +kernel
theorem h_U_6_96 : span (Z_U 6) 12 96 = true := by decide +kernel
theorem h_U_6_108 : span (Z_U 6) 12 108 = true := by decide +kernel
theorem h_U_6_120 : span (Z_U 6) 12 120 = true := by decide +kernel
theorem h_U_6_132 : span (Z_U 6) 12 132 = true := by decide +kernel
theorem h_U_6_144 : span (Z_U 6) 12 144 = true := by decide +kernel
theorem h_U_6_156 : span (Z_U 6) 12 156 = true := by decide +kernel
theorem h_U_6_168 : span (Z_U 6) 12 168 = true := by decide +kernel
theorem h_U_6_180 : span (Z_U 6) 12 180 = true := by decide +kernel
theorem h_U_6_192 : span (Z_U 6) 12 192 = true := by decide +kernel
theorem h_U_6_204 : span (Z_U 6) 12 204 = true := by decide +kernel
theorem h_U_6_216 : span (Z_U 6) 12 216 = true := by decide +kernel
theorem h_U_6_228 : span (Z_U 6) 12 228 = true := by decide +kernel
theorem h_U_6_240 : span (Z_U 6) 12 240 = true := by decide +kernel
theorem h_U_6_252 : span (Z_U 6) 12 252 = true := by decide +kernel
theorem h_U_6_264 : span (Z_U 6) 12 264 = true := by decide +kernel
theorem h_U_6_276 : span (Z_U 6) 12 276 = true := by decide +kernel
theorem h_U_6_288 : span (Z_U 6) 12 288 = true := by decide +kernel
theorem h_U_6_300 : span (Z_U 6) 12 300 = true := by decide +kernel
theorem h_U_6_312 : span (Z_U 6) 12 312 = true := by decide +kernel
theorem h_U_6_324 : span (Z_U 6) 12 324 = true := by decide +kernel
theorem h_U_6_336 : span (Z_U 6) 12 336 = true := by decide +kernel
theorem h_U_6_348 : span (Z_U 6) 12 348 = true := by decide +kernel
theorem h_U_6_360 : span (Z_U 6) 12 360 = true := by decide +kernel
theorem h_U_6_372 : span (Z_U 6) 12 372 = true := by decide +kernel
theorem h_U_6_384 : span (Z_U 6) 12 384 = true := by decide +kernel
theorem h_U_6_396 : span (Z_U 6) 12 396 = true := by decide +kernel
theorem h_U_6_408 : span (Z_U 6) 12 408 = true := by decide +kernel
theorem h_U_6_420 : span (Z_U 6) 12 420 = true := by decide +kernel
theorem h_U_6_432 : span (Z_U 6) 12 432 = true := by decide +kernel
theorem h_U_6_444 : span (Z_U 6) 12 444 = true := by decide +kernel
theorem h_U_6_456 : span (Z_U 6) 12 456 = true := by decide +kernel
theorem h_U_6_468 : span (Z_U 6) 12 468 = true := by decide +kernel
theorem h_U_6_480 : span (Z_U 6) 12 480 = true := by decide +kernel
theorem h_U_6_492 : span (Z_U 6) 12 492 = true := by decide +kernel
theorem h_U_6_504 : span (Z_U 6) 12 504 = true := by decide +kernel
theorem h_U_6_516 : span (Z_U 6) 12 516 = true := by decide +kernel
theorem h_U_6_528 : span (Z_U 6) 12 528 = true := by decide +kernel
theorem h_U_6_540 : span (Z_U 6) 12 540 = true := by decide +kernel
theorem h_U_6_552 : span (Z_U 6) 12 552 = true := by decide +kernel
theorem h_U_6_564 : span (Z_U 6) 12 564 = true := by decide +kernel
theorem h_U_6_576 : span (Z_U 6) 12 576 = true := by decide +kernel
theorem h_U_6_588 : span (Z_U 6) 12 588 = true := by decide +kernel
theorem h_U_6_600 : span (Z_U 6) 12 600 = true := by decide +kernel
theorem h_U_6_612 : span (Z_U 6) 12 612 = true := by decide +kernel
theorem h_U_6_624 : span (Z_U 6) 12 624 = true := by decide +kernel
theorem h_U_6_636 : span (Z_U 6) 12 636 = true := by decide +kernel
theorem h_U_6_648 : span (Z_U 6) 12 648 = true := by decide +kernel
theorem h_U_6_660 : span (Z_U 6) 12 660 = true := by decide +kernel
theorem h_U_6_672 : span (Z_U 6) 12 672 = true := by decide +kernel
theorem h_U_6_684 : span (Z_U 6) 12 684 = true := by decide +kernel
theorem h_U_6_696 : span (Z_U 6) 12 696 = true := by decide +kernel
theorem h_U_6_708 : span (Z_U 6) 12 708 = true := by decide +kernel
theorem h_U_6_720 : span (Z_U 6) 12 720 = true := by decide +kernel
theorem h_U_6_732 : span (Z_U 6) 12 732 = true := by decide +kernel
theorem h_U_6_744 : span (Z_U 6) 12 744 = true := by decide +kernel
theorem h_U_6_756 : span (Z_U 6) 12 756 = true := by decide +kernel
theorem h_U_6_768 : span (Z_U 6) 12 768 = true := by decide +kernel
theorem h_U_6_780 : span (Z_U 6) 12 780 = true := by decide +kernel
theorem h_U_6_792 : span (Z_U 6) 12 792 = true := by decide +kernel
theorem h_U_6_804 : span (Z_U 6) 12 804 = true := by decide +kernel
theorem h_U_6_816 : span (Z_U 6) 12 816 = true := by decide +kernel
theorem h_U_6_828 : span (Z_U 6) 12 828 = true := by decide +kernel
theorem h_U_6_840 : span (Z_U 6) 12 840 = true := by decide +kernel
theorem h_U_6_852 : span (Z_U 6) 12 852 = true := by decide +kernel
theorem h_U_6_864 : span (Z_U 6) 12 864 = true := by decide +kernel
theorem h_U_6_876 : span (Z_U 6) 12 876 = true := by decide +kernel
theorem h_U_6_888 : span (Z_U 6) 12 888 = true := by decide +kernel
theorem h_U_6_900 : span (Z_U 6) 12 900 = true := by decide +kernel
theorem h_U_6_912 : span (Z_U 6) 2 912 = true := by decide +kernel
theorem z_U_6 : span (Z_U 6) 914 0 = true := (@span_join (Z_U 6) 456 0 458 (@span_join (Z_U 6) 228 0 228 (@span_join (Z_U 6) 108 0 120 (@span_join (Z_U 6) 48 0 60 (@span_join (Z_U 6) 24 0 24 (@span_join (Z_U 6) 12 0 12 h_U_6_0 h_U_6_12) (@span_join (Z_U 6) 12 24 12 h_U_6_24 h_U_6_36)) (@span_join (Z_U 6) 24 48 36 (@span_join (Z_U 6) 12 48 12 h_U_6_48 h_U_6_60) (@span_join (Z_U 6) 12 72 24 h_U_6_72 (@span_join (Z_U 6) 12 84 12 h_U_6_84 h_U_6_96)))) (@span_join (Z_U 6) 60 108 60 (@span_join (Z_U 6) 24 108 36 (@span_join (Z_U 6) 12 108 12 h_U_6_108 h_U_6_120) (@span_join (Z_U 6) 12 132 24 h_U_6_132 (@span_join (Z_U 6) 12 144 12 h_U_6_144 h_U_6_156))) (@span_join (Z_U 6) 24 168 36 (@span_join (Z_U 6) 12 168 12 h_U_6_168 h_U_6_180) (@span_join (Z_U 6) 12 192 24 h_U_6_192 (@span_join (Z_U 6) 12 204 12 h_U_6_204 h_U_6_216))))) (@span_join (Z_U 6) 108 228 120 (@span_join (Z_U 6) 48 228 60 (@span_join (Z_U 6) 24 228 24 (@span_join (Z_U 6) 12 228 12 h_U_6_228 h_U_6_240) (@span_join (Z_U 6) 12 252 12 h_U_6_252 h_U_6_264)) (@span_join (Z_U 6) 24 276 36 (@span_join (Z_U 6) 12 276 12 h_U_6_276 h_U_6_288) (@span_join (Z_U 6) 12 300 24 h_U_6_300 (@span_join (Z_U 6) 12 312 12 h_U_6_312 h_U_6_324)))) (@span_join (Z_U 6) 60 336 60 (@span_join (Z_U 6) 24 336 36 (@span_join (Z_U 6) 12 336 12 h_U_6_336 h_U_6_348) (@span_join (Z_U 6) 12 360 24 h_U_6_360 (@span_join (Z_U 6) 12 372 12 h_U_6_372 h_U_6_384))) (@span_join (Z_U 6) 24 396 36 (@span_join (Z_U 6) 12 396 12 h_U_6_396 h_U_6_408) (@span_join (Z_U 6) 12 420 24 h_U_6_420 (@span_join (Z_U 6) 12 432 12 h_U_6_432 h_U_6_444)))))) (@span_join (Z_U 6) 228 456 230 (@span_join (Z_U 6) 108 456 120 (@span_join (Z_U 6) 48 456 60 (@span_join (Z_U 6) 24 456 24 (@span_join (Z_U 6) 12 456 12 h_U_6_456 h_U_6_468) (@span_join (Z_U 6) 12 480 12 h_U_6_480 h_U_6_492)) (@span_join (Z_U 6) 24 504 36 (@span_join (Z_U 6) 12 504 12 h_U_6_504 h_U_6_516) (@span_join (Z_U 6) 12 528 24 h_U_6_528 (@span_join (Z_U 6) 12 540 12 h_U_6_540 h_U_6_552)))) (@span_join (Z_U 6) 60 564 60 (@span_join (Z_U 6) 24 564 36 (@span_join (Z_U 6) 12 564 12 h_U_6_564 h_U_6_576) (@span_join (Z_U 6) 12 588 24 h_U_6_588 (@span_join (Z_U 6) 12 600 12 h_U_6_600 h_U_6_612))) (@span_join (Z_U 6) 24 624 36 (@span_join (Z_U 6) 12 624 12 h_U_6_624 h_U_6_636) (@span_join (Z_U 6) 12 648 24 h_U_6_648 (@span_join (Z_U 6) 12 660 12 h_U_6_660 h_U_6_672))))) (@span_join (Z_U 6) 120 684 110 (@span_join (Z_U 6) 60 684 60 (@span_join (Z_U 6) 24 684 36 (@span_join (Z_U 6) 12 684 12 h_U_6_684 h_U_6_696) (@span_join (Z_U 6) 12 708 24 h_U_6_708 (@span_join (Z_U 6) 12 720 12 h_U_6_720 h_U_6_732))) (@span_join (Z_U 6) 24 744 36 (@span_join (Z_U 6) 12 744 12 h_U_6_744 h_U_6_756) (@span_join (Z_U 6) 12 768 24 h_U_6_768 (@span_join (Z_U 6) 12 780 12 h_U_6_780 h_U_6_792)))) (@span_join (Z_U 6) 60 804 50 (@span_join (Z_U 6) 24 804 36 (@span_join (Z_U 6) 12 804 12 h_U_6_804 h_U_6_816) (@span_join (Z_U 6) 12 828 24 h_U_6_828 (@span_join (Z_U 6) 12 840 12 h_U_6_840 h_U_6_852))) (@span_join (Z_U 6) 24 864 26 (@span_join (Z_U 6) 12 864 12 h_U_6_864 h_U_6_876) (@span_join (Z_U 6) 12 888 14 h_U_6_888 (@span_join (Z_U 6) 12 900 2 h_U_6_900 h_U_6_912)))))))
theorem h_U_7_0 : span (Z_U 7) 12 0 = true := by decide +kernel
theorem h_U_7_12 : span (Z_U 7) 12 12 = true := by decide +kernel
theorem h_U_7_24 : span (Z_U 7) 12 24 = true := by decide +kernel
theorem h_U_7_36 : span (Z_U 7) 12 36 = true := by decide +kernel
theorem h_U_7_48 : span (Z_U 7) 12 48 = true := by decide +kernel
theorem h_U_7_60 : span (Z_U 7) 12 60 = true := by decide +kernel
theorem h_U_7_72 : span (Z_U 7) 12 72 = true := by decide +kernel
theorem h_U_7_84 : span (Z_U 7) 12 84 = true := by decide +kernel
theorem h_U_7_96 : span (Z_U 7) 12 96 = true := by decide +kernel
theorem h_U_7_108 : span (Z_U 7) 12 108 = true := by decide +kernel
theorem h_U_7_120 : span (Z_U 7) 12 120 = true := by decide +kernel
theorem h_U_7_132 : span (Z_U 7) 12 132 = true := by decide +kernel
theorem h_U_7_144 : span (Z_U 7) 12 144 = true := by decide +kernel
theorem h_U_7_156 : span (Z_U 7) 12 156 = true := by decide +kernel
theorem h_U_7_168 : span (Z_U 7) 12 168 = true := by decide +kernel
theorem h_U_7_180 : span (Z_U 7) 12 180 = true := by decide +kernel
theorem h_U_7_192 : span (Z_U 7) 12 192 = true := by decide +kernel
theorem h_U_7_204 : span (Z_U 7) 12 204 = true := by decide +kernel
theorem h_U_7_216 : span (Z_U 7) 12 216 = true := by decide +kernel
theorem h_U_7_228 : span (Z_U 7) 12 228 = true := by decide +kernel
theorem h_U_7_240 : span (Z_U 7) 12 240 = true := by decide +kernel
theorem h_U_7_252 : span (Z_U 7) 12 252 = true := by decide +kernel
theorem h_U_7_264 : span (Z_U 7) 12 264 = true := by decide +kernel
theorem h_U_7_276 : span (Z_U 7) 12 276 = true := by decide +kernel
theorem h_U_7_288 : span (Z_U 7) 12 288 = true := by decide +kernel
theorem h_U_7_300 : span (Z_U 7) 12 300 = true := by decide +kernel
theorem h_U_7_312 : span (Z_U 7) 12 312 = true := by decide +kernel
theorem h_U_7_324 : span (Z_U 7) 12 324 = true := by decide +kernel
theorem h_U_7_336 : span (Z_U 7) 12 336 = true := by decide +kernel
theorem h_U_7_348 : span (Z_U 7) 12 348 = true := by decide +kernel
theorem h_U_7_360 : span (Z_U 7) 12 360 = true := by decide +kernel
theorem h_U_7_372 : span (Z_U 7) 12 372 = true := by decide +kernel
theorem h_U_7_384 : span (Z_U 7) 12 384 = true := by decide +kernel
theorem h_U_7_396 : span (Z_U 7) 12 396 = true := by decide +kernel
theorem h_U_7_408 : span (Z_U 7) 12 408 = true := by decide +kernel
theorem h_U_7_420 : span (Z_U 7) 12 420 = true := by decide +kernel
theorem h_U_7_432 : span (Z_U 7) 12 432 = true := by decide +kernel
theorem h_U_7_444 : span (Z_U 7) 12 444 = true := by decide +kernel
theorem h_U_7_456 : span (Z_U 7) 12 456 = true := by decide +kernel
theorem h_U_7_468 : span (Z_U 7) 12 468 = true := by decide +kernel
theorem h_U_7_480 : span (Z_U 7) 12 480 = true := by decide +kernel
theorem h_U_7_492 : span (Z_U 7) 12 492 = true := by decide +kernel
theorem h_U_7_504 : span (Z_U 7) 7 504 = true := by decide +kernel
theorem z_U_7 : span (Z_U 7) 511 0 = true := (@span_join (Z_U 7) 252 0 259 (@span_join (Z_U 7) 120 0 132 (@span_join (Z_U 7) 60 0 60 (@span_join (Z_U 7) 24 0 36 (@span_join (Z_U 7) 12 0 12 h_U_7_0 h_U_7_12) (@span_join (Z_U 7) 12 24 24 h_U_7_24 (@span_join (Z_U 7) 12 36 12 h_U_7_36 h_U_7_48))) (@span_join (Z_U 7) 24 60 36 (@span_join (Z_U 7) 12 60 12 h_U_7_60 h_U_7_72) (@span_join (Z_U 7) 12 84 24 h_U_7_84 (@span_join (Z_U 7) 12 96 12 h_U_7_96 h_U_7_108)))) (@span_join (Z_U 7) 60 120 72 (@span_join (Z_U 7) 24 120 36 (@span_join (Z_U 7) 12 120 12 h_U_7_120 h_U_7_132) (@span_join (Z_U 7) 12 144 24 h_U_7_144 (@span_join (Z_U 7) 12 156 12 h_U_7_156 h_U_7_168))) (@span_join (Z_U 7) 36 180 36 (@span_join (Z_U 7) 12 180 24 h_U_7_180 (@span_join (Z_U 7) 12 192 12 h_U_7_192 h_U_7_204)) (@span_join (Z_U 7) 12 216 24 h_U_7_216 (@span_join (Z_U 7) 12 228 12 h_U_7_228 h_U_7_240))))) (@span_join (Z_U 7) 132 252 127 (@span_join (Z_U 7) 60 252 72 (@span_join (Z_U 7) 24 252 36 (@span_join (Z_U 7) 12 252 12 h_U_7_252 h_U_7_264) (@span_join (Z_U 7) 12 276 24 h_U_7_276 (@span_join (Z_U 7) 12 288 12 h_U_7_288 h_U_7_300))) (@span_join (Z_U 7) 36 312 36 (@span_join (Z_U 7) 12 312 24 h_U_7_312 (@span_join (Z_U 7) 12 324 12 h_U_7_324 h_U_7_336)) (@span_join (Z_U 7) 12 348 24 h_U_7_348 (@span_join (Z_U 7) 12 360 12 h_U_7_360 h_U_7_372)))) (@span_join (Z_U 7) 60 384 67 (@span_join (Z_U 7) 24 384 36 (@span_join (Z_U 7) 12 384 12 h_U_7_384 h_U_7_396) (@span_join (Z_U 7) 12 408 24 h_U_7_408 (@span_join (Z_U 7) 12 420 12 h_U_7_420 h_U_7_432))) (@span_join (Z_U 7) 36 444 31 (@span_join (Z_U 7) 12 444 24 h_U_7_444 (@span_join (Z_U 7) 12 456 12 h_U_7_456 h_U_7_468)) (@span_join (Z_U 7) 12 480 19 h_U_7_480 (@span_join (Z_U 7) 12 492 7 h_U_7_492 h_U_7_504))))))
theorem h_U_8_0 : span (Z_U 8) 12 0 = true := by decide +kernel
theorem h_U_8_12 : span (Z_U 8) 12 12 = true := by decide +kernel
theorem h_U_8_24 : span (Z_U 8) 12 24 = true := by decide +kernel
theorem h_U_8_36 : span (Z_U 8) 12 36 = true := by decide +kernel
theorem h_U_8_48 : span (Z_U 8) 12 48 = true := by decide +kernel
theorem h_U_8_60 : span (Z_U 8) 12 60 = true := by decide +kernel
theorem h_U_8_72 : span (Z_U 8) 4 72 = true := by decide +kernel
theorem z_U_8 : span (Z_U 8) 76 0 = true := (@span_join (Z_U 8) 36 0 40 (@span_join (Z_U 8) 12 0 24 h_U_8_0 (@span_join (Z_U 8) 12 12 12 h_U_8_12 h_U_8_24)) (@span_join (Z_U 8) 24 36 16 (@span_join (Z_U 8) 12 36 12 h_U_8_36 h_U_8_48) (@span_join (Z_U 8) 12 60 4 h_U_8_60 h_U_8_72)))
theorem h_U_9_0 : span (Z_U 9) 1 0 = true := by decide +kernel
theorem z_U_9 : span (Z_U 9) 1 0 = true := h_U_9_0
theorem base_U : ∀ s : ℕ, HasCircuitSize 7 f_U s → 10 ≤ s := by
  refine prove_base 7 113 9 f_U rows_U xs_U pool_U NN_U HT_U PT_U
    ⟨pt 7 0, pt 7 41, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_U_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_U_9 i (Nat.zero_le i) hi
    )

end Leaf927

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.V_meta_108609__k10

theorem PEqualNP.Outside.V_meta_108609__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841399597587110747206706003968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841399597587110747206706003968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_108609__k10.C, by simp [PEqualNP.Outside.V_meta_108609__k10.C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_108609__k10.Leaf927.base_U⟩
