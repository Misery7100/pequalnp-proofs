import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109714__k11

lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''

def asg (n a : Nat) (i : Fin n) : Bool := a.testBit i.val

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

def f_U : BFn 6 := fun x : Fin 6 → Bool => (18446461486335324352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows_U : List ℕ := [2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 33, 33, 33, 33, 40, 40, 40, 40, 48, 48, 48, 48, 6, 34, 7, 35, 6, 12, 20, 36, 7, 13, 21, 37, 12, 24, 13, 25, 41, 14, 26, 42, 15, 27, 43, 20, 24, 21, 25, 49, 22, 26, 50, 23, 27, 51, 34, 36, 35, 37, 41, 49, 41, 42, 44, 56, 49, 50, 52, 56]
def xs_U : List ℕ := [0x11f38e71cf0c00f38e71cf0c, 0x2217f07e011f0003f07e000f, 0x442892925ff5000000000ff0, 0x8f41257ff2200f00007ff000, 0xf883ffa4a440f003ff800000, 0xfffe4849088afffc00000000]
def pool_U : List ℕ := [0xb42b0905c1585b, 0x900b0803014853, 0x500807c360f435, 0x10110a03514830, 0x9002020370c831, 0xb8040a0350f436, 0xb0080945312c36, 0xa8050503910037]
def NN_U : ℕ → ℕ
  | 3 => 0x2
  | 4 => 0x10
  | 5 => 0x104
  | 6 => 0x540
  | 7 => 0x3dc
  | 8 => 0x34
  | 9 => 0x1
  | _ => 0
def HT_U : ℕ → ℕ
  | 3 => 0xd384f48ccf21b79e
  | 4 => 0xfc15d02afa23966cf6fee126de69fe1cc9d56854c9488a9bb424eadf871449e97c55b623562cb5bf4fbf707d4fb94b7035ea3d3a2d3f19a026295a18210a5d0b
  | 5 => 0xfe4fb00efd867c81fc5db282fb9ae95dfac50c50fa42b722f9a80a8af7c26529f72e0b0cf69cabebf6435b1af312774ef2b9221cf0351188ef650664ee85d33bed89c1a7ed27995ded135637eacbaf36eab9cd1aea84b624e91ada7fe83a3456e7be965ae74979dfe6855b71e0ce6ef8de5ed5ecdcd71cf6dcc90247d9b8af70d853352fd84d1022d7c863bed7b86e9ad51e4ebdd29eb5f9d268e73bd1f69182d16489d2ce8bf782caebc14ecae819f4cacc6b93c9d3fceac9576f1dc814f326c69198a3c6739032c50a95a3c505f201c450995ec3b3388bc320f94cc21a6395c1667fe1bfb6f284bcaeb6dcbc266156bb46e178ba659080ba20010db5e954eab5bc7b16b533eec6b5091209b4183a6fb3d9b996b3a359b0b31a94f9b18c4646b127a219af0a986eae9650c0ad0a86f6a9f371e3a96ef0b3a93f2a0ba49e0387a2593f78a2329046a21e6ac3a0f441389f8a017f9eab31c59b63a1e39aee3e6f993ed63297d4d0b39644a4d695e6bacc958a3bd4957ba4359403d20b93ddc643933c60be933a047c9316528892cc8c5691e4309d919d95cc919ca5079175866c8fbba1dd8f2b063b8ccd41998b266f0f87a8741084a994e1846041ff82e3a3068280c7097f92a5dd7ec773117d2190cd7cd7dff87bf65f457bb151af7ae8a82279f97d9f7926123178c2d66d77aca38c7776a47976149f6274fdd59d74f0888373615d1f72f8e59e726e942b72163e6170f5a2557044980a6ee7e4df6e9951546e6221bb6de72b226d6ec45f6cd0a2da6c684c1b6bc614916b0bd88669e23df5694324ae692a63fa6903e79f67c31e3067b4403c67307f8e668a6ad76641aec364d2726b6478b1486429dfa762d2342a625d8d1d61965a725fa8396b5fa3c8c75df178d35cd259465ccb4be85be979345be6865f5a0f1da858f474c458ee4fb758c55693577f5d47569e7c2a55b4364f54a71bd352c5c2fe52692d0b5173807f4daed3fa4d5dc4b24ce7046a490d9d5447cca21f47cc52ef476b0b43471d4bbf44cf687044b48a4c43abc70c435b7a3040f74147408ec10e402948a43f8030ef3e6176ef3ce8b5d73cc7d9733b2e65cc3a56d317379203613555b9de33fd338f33c8b8a032a58a3731ed76832ff8d5cf2fd0d91e2f7e944b2ead16ee2e7320d72c52ca982a57720d2a2432f129fe17ab295f32af28e768ac289fa92826ea6c36262f65d72598970a25591016246973ca23a2a1f32320cfe4229662e42231a46220f835f520855b281fea3c5d1ea1fafc1e98f1871c75de211b5b425a1b5a4ae91b454251198b0bf81814380216f148fd16445356148b462813fc7f3c128d190410e2b07f1064ab210f9063bc0ca3d9970c751c780bfc2a990ae01ebd0a6f16200a2f69910a2245590711bacb067c3a220671889b04ca629504ca46770410302e03b8cfa80380843f02e16d7b00110537
  | 6 => 0xff2d7d1eff0ba5a9fef4a30dfe654c9efe5694e6fdf0cc79fde20618fde1be3cfdd4229dfd6d6faafd37aa65fc94ca07fc9086acfc7ec89ffc4da2fefc3575cefc35269efbd63841fb626d54fb49d4e8fb181840fb0de4d2fafb55aefab7e94cfa9b925af9d41d39f9a87728f987f67af987f5b2f97a0f71f95257e9f842c79cf83899e3f8302d0af81fcabff7fc08f4f7bd5d96f799afa0f775c359f774192ef7729105f767d99bf70ab0a4f6f53387f6eaf48cf6e49334f6b5699cf6860440f67f1ee8f679f8dff663c958f630bd38f6194a61f6061e11f5d6b6cff479bf88f46b5bc8f44f943bf43c1717f41a0b43f3fc53caf3f837c9f3f0b49ff3cfb822f386854df37bcfb4f3519ef1f302ff31f2d1372ef248e0a1f21626ccf20cfbb1f1f0cc47f1e8aa13f1a3f88af1a29444f1946b46f17b82eff1686855f130ad22f0a9fbfdeffa6a6eefb85953ef8dda2cef6e464def5825ffef47a36def3adf52ef250cffef22fb80eefbea2beefa53e0eee9dba8eee82438eeb1145eee2c520aede386e2edd4cf2aedd36bb9edcad190eda2a7d3ed7ad1aaed62f1a5ed4cf30cecd88d3beca5743bebfc2187ebcc52bceb553666eae0a798eab9cd1aea99143eea8646d3ea1697c1e9e49d9ee9d57327e9aa22e7e97c88c3e96eb41ce8dbc3b5e8936387e88b51a5e86bacb2e85479f5e79e3b45e764c89ae7325c90e70e6aeae6ff5b3be6ef1b58e639829de61fde38e5fbea0ae57f8212e515650fe488a4c8e461a97ee3e9b544e3a9d29ae3a59664e3a2b978e3a11f9de39ac58ce3972ec9e3680fe1e361c94ae3072d01e29610d7e2816e73e221ab5ee20dbb51e1e210bae1c159d7e1adb52fe12320b4e10827a2e0d50ea2e0bb9e47e0b49208e09777eae080a7f0e001d5afdf7f716ddf7e2334df5b106bdf4ddcdfdf04eebcdef7eeeddeb8916cde7a246fde418bcade3c0583ddf03dfddd7618a8dd575132dd23fa4edcee8807dc89d7bedc75f6c2dc5daf4bdc2efe80db36af74db2f5ba9db0865a4db0223eadaf67fe4dacf37a1dabfec55dab36fa4daa2cfb1daa28081da581c84d9fb3be2d9e05f3dd9de1687d9d20bded9966ea4d968c317d950da94d9449272d93aa19dd8f5f037d8becafcd8b838e1d8afc2e5d87de934d8585252d83c36ded833c619d7c16fd4d78ad6f3d752731ad750f1bbd7292c6ad7264ed8d6d1fa58d5ce980bd5bc9e1ad5b03a94d5aacf5dd541d710d522c37fd51e4ebdd50b3e2fd4ba100bd49e171bd493a527d4441a20d4303416d3813504d33e3c7cd2d5898dd2d496a2d29bd97fd283e64fd27f32c6d276e9c3d1ffd625d1e258d6d1c5e879d1340085d10eab35d108e31fd0a15af8d07ede45d066b161d061c0c4d0225ac8d01c40bbd001c529cf9e0705cf93389ecee9a041ce50caf4ce38fa19cdff4581cdf176bbcde46c00cdbe7fdecd5d735acd1e6e41ccba511ccc7cc4b4cc67d6cfcc25c460cc03903ccbc45470cb8403f0cadc7a43caa587c3ca9f6d32ca74ba28ca59a9d5ca5795ddca3e60c9c9dcb5c0c9a46a8ec93861cec8e477e6c8a7d675c83b1fd5c8338f76c7ecbe25c7e9c99ac79bf31ec793650bc752ba61c74402a9c633c40ac61c6e5cc5ff7511c5f95004c5f90d8ac5f3ab81c5ed4f34c5d863bcc56d77f1c56a30d6c56721eec52b9c75c4c469e5c4a139bac4897873c4810b9ac4697051c45fc615c37974c6c3355014c2ef1b1ac2e7892ac2e64c77c2cf0361c2a6011bc2849830c2358811c2214c35c1ce51c3c1af228bc185913ec1851d3ac181c750c1227317c11335d0c0fbaa51c099c13ec04f6a9dc0214bf4bfe7e470bfd33822bf9a7affbf30edc8bf28f82abef17f5dbee5f58ebeb04e63be5ef8a1be4131a4be2b0856bddbbc19bd7c67e0bd605b00bca95f66bc983387bc3333bfbbdbb459bb6c1c31bb587c6abb1dba81bb05f51bbac98810ba49a0b0ba167293b9e444efb9d81b87b9215e77b8700314b84a20c9b8496bfcb7f6c495b7d61cfab7c610fab7b8590ab7b1ec55b79f8586b79cf1b6b777af4ab75950c3b72592c4b722d8b3b6a9a4c1b6683f6db5d0f9ccb5c5fafeb5be4b9eb59e6b69b592e1feb591f029b533eec6b4f601b3b4e86b1ab4d56d7db4c5d063b442a429b3fd5300b3c5d445b36ff2feb32ca404b3247843b269f686b268d256b25d0ef0b246379fb1bbe909b1ac70efb1a1799ab1985128b121a032b118a198b0e443a6b0c6c52bb0bdbed7b08562ccb05fd1aab0063b8fafed07dfafdc891baf763d02af5d9c46af37dffaaed20744aea414d6add5c78dadca3ecdadc9acb8adc95d88ad8af830ad844413ad80cba3ad7258daad58df88ad0f85faacc2be72ac965e8aab6901c8ab3fd324ab27aaffaac0cf4faa75653aaa571c24aa490a9baa1ac8f1aa0ea0e1aa0a490da9d5e4e0a961cea0a941d045a90cf2a8a8f0c46ca8ef4372a8d4f5c7a8aa230ba874b469a811c471a7c971d7a7391060a7373bc7a7249b8ea6a0ef5aa698fc6aa6712ba8a66e0021a5f570dba5ebf833a5cd20b8a5c01444a5b15c8ca5a5e854a584347aa572c3bba56f24f7a503d9eda4f8381da4b9779ca49e0387a464352ca404cc42a4047d12a3e3eda7a3a23843a3507942a331c3c8a2fae423a2ef8c33a2c4e40ca2a56421a28041c5a270a876a23dc9e8a21c0194a1d027d1a1c471e3a19d30a8a1661c1da1601b2da0b6eebaa0995ab0a07dd0ada04f6c33a04e343ca03fe0dda0342788a0135bd99ff10fb29fe5cdbf9fa853e19f6f37e99f61d57d9f60177c9f5bb0709f5256679effbf8d9ee4c0e29ed61dec9eaa0bdd9e84c0109e4e755c9e4de77f9e4922779e0ecb649e0082059dfe37e99da60b6b9d866c7e9d6bada99d564f069d27aa7b9caf0ec79c3def049c13bd079bcdabfb9bc989b39b27e50a9b1027fd9a2f76039a022b5499f0c3dc9963c1ba995ef5869915e1b399117263990ebb4e9900039698f1c8cd98d31ebd98ba0b8798b7cbce9897e3cd982a0c0997fe68a497caa3f69765cb829747ac1b9704044a96ecb34496806ad2967dc3269656b1d19648d424960bdc0495f5e06895ef65ec95cbcf0e957ba435951fcc0d9506ce7f94d5995094aa218794a9d25794a0d76a943354e194233d0e94003be1931ff69192cc5a6f92b2ffd092affe0c9299023c928735bb924fd5319243a6349238884b9228400b918ce8669131a40c9113a00d901969789006851d8fa405a18f705e818f6ebab58f30443c8f2f7b7e8f04586b8efccf038e680e878e579e998e49e2fe8df8df948de5e3338db0f7f18d9a9b4f8cd4a63b8cb0ab788c66e2898c548a328c3fb7aa8c30fff28be3b06a8bd805d58bd4f6ed8bb89b7e8b92cdf78b47c3f78b1ff32a8a532f4989b1672e89a558db89a325138992003d89834885893cd860893c92fe8913d7a488cf64c8889f50e38899ac73888af4bb887de85a8866b84888433ec387c760cf875c9d5587342145870b35f786f7bb4786f675a4866ac47f8628b272860bceb5860b5bf785fbd82e8596cd29852be8b7851b742284edf76984c52cbc845952168425a3fa84004358834b9c9d8346cfaf8219910b820c0d0882056fff82032a3782023a6281ff293081edfac081d2115581b1c64c8138198b8113e8e680f85c0e80e057938097013280878f558045f086800a8a8b7fd1be297fb457a37f9e25107f97a3bc7f5dbcb97f5278917f20482f7f0dea887ec773117ead3ac07e8b89e67e34f73f7db85bb37d3e9cd07d180af87d1765c07d0962d77cd655377c6605d57c2ee5bc7c2e1cfe7bcc8f647bad293a7b91e5cd7b6cf7797b5640197b33a5627a9e98477a99fb8a7a46403779e95cf579b37b9d797374ba793abef979304a00791de4bc78ed5eb578d8399378b7177b7845353c77bebe9c77a7f920779282cc777708617741d7f6772ec4a876d4fbc776bb26357661b5ba759fee94755a0d27753f25d875249ddc75031ea574cfe57074ca01937489a79074470dc473b5672d73ab650573842e6972b09fcf72a505187296d5127265a820724a68cf724a503b71e3d64d71db1fa371a366067191b9097173c1027135fe9f710495a570b6df9a70a84bb0707b65fe7066d18a705dce8c704741e86fc5bf816fb4acdf6fb3128f6f69bfea6f2d8a476f2c71ae6f29de5c6f2210d56efd8bc06efc99646ef7521c6ee7e4df6ed0b2d56ec2e2296e01dd0c6dfbcd3a6dacc2d26da6e55f6d3379cb6ccb3a366cc4f87c6c9cc6906c1f318b6c1af1166bdcf9f66b8b58a76b7b6e556b5780896b1cd6f26b1868326b1819026ad8f57c6ad43c6c6ac5af6b6a5fc1046a455fb86a4250d06a08d89c699b5852697d8ed868ea481568de7d7568d0eaf068cac86d686b98f967f762f06732ea4566eba5ac66b9b5cd667ce49d665ee4b16635959665f356cd65985c00657290b86562114c652adfb96513af9c64b6f77664b163f6643f0b6663fd4bd963cffc63631e8d98631ce3c662e5a93b62d17fc762961675627fccf9626899bc623b80fa620e4c5e61c8a313616df8b960ddf32160860c1460775daa60139f865fdfbfb75fb8ae625f6dd8955f5d84935f50100c5f3f9e045f1f84155f1c89cb5ee7a12c5eaa12d05e990d9b5e97dd675e3795e15e08b3405df6abc75d9551725d9406c25d7a077e5d6238725cf520b45ce120505ccfb2c95cb1b40f5cb146955cadd1f45c98963d5bef2f345b2485995aec56205ae29fae5ac5e0a75a61e6865a50a0905a49f79d5a394cfa5a2c23f959f84e8959d5730359c399fc59a53a095982f610591e00d1591992965906d73b58fe35c258b62cba57abdf8f5786d07e5756335e56fc2b28569ce6ef56873e775645fce155921f8d53fb05dd53f4e0d053449be253406b7f5327aa0b5314fcb852b9675452a56daf529ed4f15280a61252698b5252683e2a523c226751f4c1c951efb66551e411e651e231a151d8fa2e51aede1a51ac5f4251a53b545169dac750c5031e50bff72a50bb5d4f5096e47550777db6501903ce500b562f4ffa8ad14fd021474f9e90ab4f94ecf74f74655e4f62c62e4f24397d4f19e2dc4f00ac7b4ef8c9ba4ef2f7404ee9cfc34ec57fca4e8f99d54e4dd6b14e24ae324df608514dcbf34e4dcbe5bc4d9cd46e4d9362c94d644aa34d421a2f4d1ef7e74cf4cc9a4cefa64f4cef48b64cdcdff14cc8c9ad4cb024f74c2f057a4c143f424c0bf8574c030b7f4bb3441b4b4887294b40fd154a7a13464a785db24a4a53d94a4930e94a0cf55b49b8293c49b77bb4496c871c4936183248d3689c48a84dae484bb57b483fe654482784d6480f375147c93fab47c1524d479b2b45478d5c97474bd75846cda86646b7bafc46b5ff0b467962514633e41f460955c2460578bb45c8026645a0f5054558ff8f44e74cd544cc3e9444bfd06c44ba260d448954f7443579a9442bcd584414097543c322a64385dff74358b74b4302edde42990af9428999bd4272e087423e73bd418a3da94159dc27411f5910411a9a5840dc2ef240d904f2404ae2db4020a2ab400a00f93fe00e9b3f7265f33ebc09b83e46e0a73ddb32783dcb93693db7e1383da399b03d72eb3e3cf212443c7a97743c7306de3c347c2b3c1b06b73bd5df2b3bb7d3943b9d43803b9272db3b17ea373af4a9d13ae9e4b63a28deeb3a17fb0e3a11d60139fdf5cf39f83b3139f2036839e1fd6139d0ca3239696a6a396144d138875cf2384c1b0a3848f4a237da43a337c034de37ac46c537a3dd1d3774311e36e93afd36d5f5be367447923672f8633626f50d3620e78e35c7a0d435c751a435a3dce33597c2e53535d4a13521714b34f4985a34c5c6b834778583344b96b4343638fd342ee5af340b731e33a75c4933a44d613347b8e033390f353332cd7b328c26d3326564d232462df43210c58631fdd1ac31f3e8b4317a335b3133275c311a4ff0310c2ed430fd16a330a58b7d304794a2301149ee3005fe162fc2e83e2fb8ae822f883b3d2e7fcfe92e4dd0922e1c3fd22dfa07e92def0b182dc7fbde2d91b12a2d66239d2d434f7a2d30a46b2cf27ffa2ceab99c2c38e28e2bd86c132b49b8e32b2895c22b26964c2ac2d8282a6b20d82a0721fd29a3f4bf293f54c629331dab28ef662128a6fd88287dbb682859e49d28433f6428147ca627c5dea627a519152791768d27746ec4275a1a2827494ee326fcc53e26f66ffa26f5c59226f35ba726cc4a522681748525fde98825f94aca25b353382546e5b4254502c62513b8852500afed250060bd24f966ae24ea2fad24ba991424b4ee8724a8ed622475d4622472d29e246d5c7b2456d93223d00d71234aa34d2325968d2311b38e2302fbd622c6425422712be5224d0b5221f339da21f17718214ce8ea20df08e720a179532061a0c71fc08aeb1fa3aa101f80fa7c1f320c0b1ec017151ebf7b7f1e8843601e6e4bae1e2857341e1325441df3d4841df2f9a61deb89cb1d8fdec41d7b2b1c1d62be4c1d4829451d0feb6e1cc189be1cbb95901ca8a9be1c9bade71c99ed7e1c933cfc1c34980a1c207b741bc132f81b9961521b743bc01b461d171b3e2a271b1e08801b0224831ae325881ad422991a8b16841a7ebcfb1a6e69141a4dc94d1a2cd7b21a25883f1a17b4c619ffccbe19fbe74119db356719b270e119a53075199a518d193bc0fc1913653d18f380db18d44b8418b8d744189e6fbc185f5d4b17d235d617ce308917becaf217b9350417aa578d17a926ff175dd539172defdf16e50b4d16bb30f9167fb682160c65aa15ee07a115e23a5d15d2d68b15b86bca15763bd3156e817a155776d2155694e014f96f4d14ceea971463dd501455b61f143bf81913d01a2313c15fed13bb082213ac506a1396cd65138d1cdd136d628f1350e9041335527a12faee1d12d6bd7812c6e00b129ce58e124a63e71248ed2112409a86121337de11fb7cc311dfde6311a6691811557ab21111649210f61ff810e7e84510e31cc110c753b510add3e91080230c107b5559107aca5a105724b40fe007250fcacb230f9533140f6c788d0f5d37750f22d3410ee496e70ecc37690ebafc200eb7b7ad0e76e10c0e2e3b250def6f420d9a47130d8cfe410d2ce39d0cf3d77f0cdb9e560c9672290c8954370c864dea0c53b66e0c31fe790c0914c90b9bcda00b58137f0b2801630af8f7580aec3a3a0a9b0e250a822f230a705c380a2f69910a29eff30a2481a109ffe83209897c050986d866094fa7700914e23d08f76ebc08a53bea08a442e9084fb5470844be97081b756107eca0e207e7d10b07dce87b07acaea90752ec21074e9dd6071b69c806ef9e6006c7c9c106522ca3064c7c2206311c2705cfa5a80538e36404eece6804afb67e0444c70204116eaf03f6546703cce35e03a6aadf0371a8030343f9f2033695940321be8a031f437a02d783d802aab65c024d9045023d675401e17961015ddda900e4e56700d62daf00b6fcd00075b3be006e6382004adc2e002b1d980024d3db002106fb00105dd9000a53f2
  | 7 => 0xff9a5d93ff16770afe5694e6fe138ad6fe0c2324fde20618fde0075bfdd492e3fd5bfd33fd332b70fc739b03fc4c536ffc367139fb9daec1fb55aa95fb168768fa9a3949fa666acffa2092a1fa0952b7f8cd8fccf799c1daf75cb63ff75634ebf6cd41edf6153a7ff5912d9ef5171a2ef4fd85e7f448e24af4162e78f3f3b6a3f3e55a4bf3ae6fa6f3815347f36ff480f360932ff339e8e5f32b88a8f32736b6f29ad9aaf278e49bf26f2f48f23641aaf21f443ff1a29444f17b82eff130ad22f11defa5f0f05bbcf0a07edaf0906e2bf0295495f02754b3f0025c36effa6a6eefb6a8e6ef830261ef7d4fcbef69b57eef5825ffef250cffeef3ea18ee86a6f1ee6e6066ee621b53ee11b26cedd4cf2aeda7bbefed2ffab2ece85320ecd22269ec8892c2ebfc2187ebd74494ebbc3d2eeb5c8632eb161496eae09bbaead49786eaa1fe71ea68ba5cea5a9eb3ea494f17e96eb41ce8badb97e8a98c76e89a7f3ae84d63fae83ce73ae7cf1beee72b1d56e6f8fd0ee6d5d64ee6049228e5b1623ce54f832ae52e35bee5126b66e4ab8492e4a2f601e461a97ee4563d8ae3ebe3d6e3d98245e3aedadde3a2b978e38a8f8be3680fe1e2d7336fe2b85c88e2b38ac8e2816e73e2429122e235e72ce19c3a1ae1402ca9e0bb9e47e0b423aae06e9600e00b47f2df7e2334df55f42edf34e32adf17b4fadf04eebcdeb80957de3d008cde07b776de065330ddcba4ccdd795603dd7618a8dd25f633dd1da4b5dc8cb266dc5c5b05dc3aca8fdbf83380dbe3bd9bdbc95716dbc50764db9ade96db86ba6cdb2f5ba9db041f1ddaf9f694dac45a74da1c779cd9d20bded9bb31cbd9af9b18d8f793aad88806fcd8475ad4d83c36ded81765d9d79e8b03d78ad6f3d6086e38d5e958e4d5738d7ed535461ad4cdbd6ed4b681e7d49cba9ad429bed6d4096cc8d359eefcd2b63c2dd29bd97fd25fa8f6d2434dadd21825e4d1cd8247d169001cd1565e80d13fdf94d0c5686ad07ede45cf9e0705cf7bbc44cf292fdccf23cc5ccf17fe20cebaa936cea253a6ce45cfa6ce1b11d5cd9e9e6bccf2eda2cc98655ccc41923fcc3b1072cc199e77cbe0e551cbbecf57cb8324a5cb04f4b0ca775a2bca7354dec9cfdb40c9c1f97bc9718fb5c9396c0fc8c7f896c88f3ffdc7e9c99ac7e025e6c7ccdb42c74d55f3c74402a9c741e96fc70cc5bfc68aeb58c604e337c5f90d8ac586a87cc56a30d6c56721eec558a279c5433031c4875adcc446c760c3f9421fc3969fe7c335b944c2e83125c2e4e021c2cf0361c2c3976dc248fa7cc222d470c174dd2bc0e14fa5c0a74acbc061f6b6c00320d4bfdf1dd8bfc961b8bf85f8d7bf4caedcbf28f82abf09bacebef63694bea2ef45bdc409eabd77080dbd5d0b19bd066013bcf476ccbcc57fb0bcb421afbc8619b4bc417d4fbc2bfcbbbc235681bc1d1086bc169fa0bbb94ab6bb6b2fa8bad88d37baab92faba91c418b9f18f22b9ddc97fb974093db94033bfb935df93b8cbb20fb8a416a9b89c1b60b891d73bb858f473b855e6a9b76a3a12b7501415b72be370b6ea70bab6bbfd62b69f89dfb69529b2b6123e77b5e225edb58fd45cb50c55acb4e86b1ab4de34f9b4c5d063b4b1cb4bb49c2a61b44bf773b276c6abb26333fdb25d0ef0b20b8907b1b59a61b1a835b0b16377fab0e7e2ecb097ab5cb0644461b05e3ac1b051c6f2afe28cd7afceb588af685c57af60ffeaaf479bfcaf32c24daf085439aeef5dc7aeb80df6ae3cf0edadf34f4dad98f255ad62c36aace8c393abf07effabef654babc2d397aba190c5ab8e693faae32aa6aaa1a21aaa75a3caaa490a9ba9feed2aa96fcc87a96d4483a9433ad3a9151c2aa90ed07ba8f0c46ca81cc860a7dee998a7d72eb7a7ccdd57a78bbb8ca769b407a7391060a70b93a7a669901ea5ea569da5dd1934a5c56db5a5b357bfa5b15c8ca59d2f9ca56f24f7a55ab362a54d4493a52b53a7a4a94acba49a1038a48bfae3a474282fa45a8381a333befba30d63ada2a89f8ea2816957a270a876a24cf46fa0c33708a0bdf923a07dd0ada061c495a00b2f9a9ff10fb29ff052049fee3d739f1e50a09ef5dbfb9eb21bd49e4922779e0538869de6846c9de413399d45b0869cc13be49caf0ec79c26f0769c1838be9c10108e9b9bf7779b2d90a29af58ae69a6164ea9a25aac8999077ca997344e69935229b9900039698f66a1198ee06cb987c9c0c984b23629824a66c97bc23d897333d699711708c96badb10966e07f995f7ba4195d9cacc95d240b895b265b39585d31f95505eda95449e6495287e35952692cd9506ce7f9502839594ec66d894cb7ed7947f13e2944f906b940a352793ad4bfc937a32fc93669b9b9360c2a19304ae4692b1f93f92af673e92af14a892a6fa099299023c928773769229f527920c5a7c91ff7b1e9104e12790d7646e90514784903238a8901969788fa90e288f30443c8f2010728ef600028ee400b18ead14248ea52cc28e874cfc8e5e8cfe8e579e998dc3da198caa4ad08c76673e8c30fff28c2593fe8c064c388bf0e63d8bc5d7548bb05dd18b99ca6c8b695fc78b487fce8b3c75828afdba868afd76ac8afd6b568ab881c78a6017968a589fb189ce50c488c2ef3688b6cf7b888af4bb88512a9f87e2b22a87cfb8d387b2625186d69470858b5a2b8559d09e8527eab58510c444848dcaf584420efe842341df83adfd3f83865c1e837a10cd8332efa682e1821282cd6812826b874682433fe4823144b88225344d81d2115581673961814dd53b814662368115f9718115b8717ff8f1da7fdf4dff7f9e25107f97a3bc7f8481a67f6982997f54f3427f2cf9a77f0d7afb7ecac6c87ec82e337e6892a97e2731db7d9113f27d6335de7d180af87cfb03c67c915cdb7c8de2377c73cd437c6a44097c64d3037c3154a37bd8c33c7b92c3b37b8226fb7b6cf7797b24bb917acbcd737a10388c79eb08bb79e53a3f7957a5b9791f24f778950ef37894bede77dc1bc477bebe9c77909fc8765061d67630291c7616e26475db5b2775a0974c7571af6f75249ddc74d4044274ca0193748c0dd67464a07b73f32d0273d098697395d818738673ff73842e697329ee367285ef9e725d3a4a71ce1c8471bfce127140e62971370ef9711cc1217118c8c070b1dce870998f3f7080e073707b65fe6fb3128f6f83e2ff6f0792666edfe4676e992ffc6e7d4ff76e3ab2566d7968a66d4d224c6cd3edd46ccb3a366cc4f87c6ca80a246ca327066c8e1ce16c3eef976c212cbe6c1af1166bec67686bd9ae9b6b726faa6b6d31c56b42f3a36b10fd376aba683c6a98b62b6a4e33876a1cd3a469bc47eb696b78416963748369612578693a142368f2d6e668ef3e5668c35adf683acf786810e82667959cd76741d40c6724295e670eda0c66e47f22667ce49d66173a8965f50c6565f1c79d65bb1a41651cc38e64730d85646b682b64227d8863ef91a063e2d944637e1e27632bd4ae62d17fc761ad1ff361a2e4c460ac3bea60989cf860736d1d603cce0d60139f865ff78ce25fd895e85fd127d75fb3bc195f7795635ebe6f925e9c1ee35e8b4ca65e6480265e176a405dc277465d6238725c203ab25bec58915b9467cc5b614aac5aece8e15aa9bfe55a72d0685a4736c55a157b7e59fca42359f968a159534009593d91175906d73b587a2f7b5871112a584dbfea583968a757c8b0ae57b909bc579c64875779d5fd574cd50756ccc53156a01edf56873e77566f7047560c476155b8c8b2558b3bf2556b50eb556848c95563d50154a7b4b35472f1975428de9153f6595053d0765753449be253392fee5302632352a0e838523df24c523b09dc51827afa516451ad51211f08510f836e50ca942d502a762e50031f3b4fe36d724fa2251a4f9e90ab4f80cd184f79ea014f74655e4f4968274dfe0b4a4df608514da3ccc44d9f1a044d807f0e4cc8c9ad4ca80c394c437ea34be6c2894b8e365d4a9397214a8e86a14a77f6024a6e8a7a4a642fe74a5a6ab34a18bb3b4a0cf55b49fdc18d49c44af4493722074936838f489f19b748557844480eeddd4807995f4799227746c5ce7346c5326f46bd53a146b19ca64657b65646335f7f460578bb458c9956458b15af44dc4fa644d2f6aa444635af44193b3743f97f8243ce5d99432b9f7142ec5f2c42d2a80242bf421b428d5448428999bd414f9c33414ec4d5410434c440d81c24407e0d8b40659f993ff6b3433fc57ab83fa85ace3f3569933f1749093f0293dd3ee0aa813e4ed1d73ddd2dab3d5529933cf7d4a93b56b62c3b3019153a8d756a3a7ebdb23a79bba03a01c1af39c91d0b398b2d8b396cd919395a42c4392c889938bd95b238b080513854821937c1d918378d282137869dbf3774311e374a379337175cbb36ee283936acefd5365028f73626f50d35fc746235c7a0d435c751a43574c88435178a7b34f4985a34da92bf34a84e91346e8f7533d12ee433a42c5c332ed7e73327af9f33005ac5326665ef3256692b32366d923220637131e044a93185640a31283d3b310e2a0730ccff1930cce5ae308625ef3080c201304794a2302a2bfb302a198f301149ee2fe274642fc2e83e2f81a4682ec05ab82e02d6442ddb0d502dc00eca2d681ed02d5068b92ceab99c2ce01ab82caea1c72ca8e9ce2c49ba922c0f4a922bd721e82b5d05e22b5b748c2b26964c2ac2d8282a9052872999a9ad2956f9082915b8aa28c0bbe328553faf28433f64282eba9527e772b027d2e41427b35fe62787090d2732cb8e271fd5ee266b7a99262b2a1925edb00525781c1624fa77972472d29e241f516023ecc9b92271a944224ae4ab216d30f5214001e5210c838520af55a020816515206a7922206801541fa2df311eeb676e1eca24db1ea41ae71e8ef2651e896b2f1dfca4e31df3d4841de868901d7e0edc1d51c0a11d1fe3511cdb59de1c7be4b91c6be4ea1c5a1dca1c13e4991b9feedd1b743bc01b68cfcc1b6306871b461d171ad9aed01ab257dd1a4dc94d1a2c90be1a20a69d19d80e9f1979c3d918e36dc318603e9b17d9546617ce308916d4d783160a08ca15f3f7a21548bf1a14b20166148ea8ef13f0833213571a9312faee1d12d6bd78124a63e7123a0e78118b91f2114f372a114dee991120603310fc5ba010eb6b3910e31cc11086903a1058f9c0104d9e8c0f95971e0f8b88480e5536040dd8ce5f0d9b97ce0d66a2d40cdb485e0cc55fb30c0914c90bbd71120b1bff0a0ae70a100ad20a9a0a9b0e250a5793700a3c329809c364f109429eac090c68aa08ff6cd308fdac6a08eab75c0862d63b0807039007d7faac07bfa54b079f2539075cfc2a06eed57006864013065dd9c7064c7c2206162fcd0573174a057186fe056b0ad404dae45804d7f5e604afcad70499e6230468c58304199a14040e1679040b7099039c45960363be400347fc4c033695940303babb02e43e2802bc3f55029da6280243b505021196de01c4ff9d01b75e6f019dee14019259a200e4e56700d62daf008421f7
  | 8 => 0xf36ff480f23641aaf02754b3e7cf1beee72b1d56de065330dc3aca8fd88806fcd0c5686acf17fe20cebaa936ccf2eda2cc41923fc7e9c99ac248fa7cbea2ef45bad88d37ad62c36aabef654ba7ccdd57a70b93a7a5b357bf952692cd9299023c901969787f97a3bc7c64d3037a10388c7118c8c06b726faa6aba683c64227d88632bd4ae5906d73b4a8e86a14a18bb3b43ce5d993b301915392c88993774311e36ee28392ddb0d502ac2d82823ecc9b9206801541df3d4841de868901a4dc94d0d9b97ce0a5793700303babb00d62daf
  | 9 => 0x9299023c
  | _ => 0
def PT_U : ℕ → ℕ
  | 3 => 0xa312000e302
  | 4 => 0xdb302001522000db330000821200db340008f312006f303008f303002e2200085220009a31400c831400dd32000e832300e43030014b02
  | 5 => 0x3810003ce20303ab30402a5f4003a430101313400015b04015d2300439303011d340009630403c7201026b35004dd20102a5a1204d1100016f210035b31403dc3510209210034430403c610404ef35004d110402a510003e931401df250048b33004c530103223020443350008c21200187140208714032b34102e5305044b33004611040345221040635004a92210435340046110001523300317104052035104b6301000130104b4310007221004ac20303e23040317b42024d304003921402053300468340018735104acb5104a9b51043535003c6a0202fc314031710004a9b4304b335003e935102a51040187314017b210015235001bf3400223304003810300b031404c5340011d350020873500c431002b73400284303044c330037010403dc34101a2350043533001b230404cf3030002210025210002d3b030120330023e3030020250047231002ff203020535003ddb510400351020c210022f30303dc3130251350037010003c610004a9b41022f34000f1350031933001eb3030372340013630404fd26001eb34000aa330031c35100e621203b6201025d3400368212027b33000f234002bd34002e6230043230100fb30402a5b0204ed21002f432000df35100e6303015835104d1f0301bf3300392340043120100cc30401bf3500068310010c3310252104002c330018b340020134001f1b030317b3200b031501e53020377212052b31401d43010297340015234003bd210008d3140231320013c3030251320049b340022f35002c034001b235004b17350317102032235003c610300c971401a971402d13500033350025d3500443704001873500f331301eb350018731303e93130298350041e70401ec310052635100df34104b6330020534002013500434714031c314015e340012b22102553500204730003810404f73040242350009c3400018331031710302c0350026334002e53020252f1300e52300318210004934000cc350040122104a135102d13100033340038f340044c3200018b50048f30403c6b12048b3240038a1001d0b4100b03130206201037233002a510300b2201010f34103f13300038b0202fc313037235005013050265314025a21304ef303044330400c7301050136004d932303be33004ef340020833104d1b02041e30404a9b53027d331022d30304f7301029a33001d023000db350001e330049c3030380330016b340036833004b4340013c301052b31303d4304031710104a1341034e330010f351
  | 6 => 0x26c20401e820602022210002102000110501b7203014a10303a534002b13050223103004d330030810403b6304032d30402e433102a236002a2340002335003d610503031050295750033a350002b221030010402af20301ed74002e735002b5a0301f0360006a2030084340037172003b1203001335002f61040175340010e304033836002fd22102ea221002f100032d35000aa712001d10002eb330003620300aa102023334000b2350012933000ab221023134002123600299340012f33002e910402e2330028c3050300b41004e35001cb7140341b60001522102f1221028f340026c20301e5b24000d100011c104039eb200229341019722100a62210357f420118104006cb3100b02040381340036fa03009310101b1a2103b82210264100006d3600134313009370203461000295b0300db20203ae10503ad105039922101b1100010c10303ac10503d122102d036001e410301ed10001cf340033110003a41050362a120203203039f105039e10503b02210192b0201d810300fc1040264304019620503c722102bb10500c3a030040a0301cd10303921050093701014c3030392720010f360037a221025e100025930500ee10501f1705001520602012120387105027d305004d36001c210200c030402b5203010f350006c10102aa22100ee1000350221029c2210156b4203cc3600258340018f360034430302c9304004971202e6221010f34000aab30037610501b110102d7203037110501403210204601005b10201ed73003b635003d7214036b105026870503a6221013162000c6304018b22102dc35001a41020338350028e102036610502c935001d234003ba360030a20301e5a510287104034130401df3400264a12033d100010d303019910302801040357105021c305027e105036a36000c310200c21020192103001db32006a25001d534002d633003c3303004a1020023360004910302a4360020b361023e10002663030103313035d22100a430401a820300ef3300130330018f30403461050310360020a3040268313033b203026d105019f213011ff040013360030172000aa1040328330033d105017810200a5104026936003cc304030230300a830402c8304001220401ac35003a6204006f22101352040310304025e1050036b63009d1030094b30036122102a235002502210352203014834003ae10003aef540397214003c20300931030340b40003621302521040386305032810501e7360033a36001eb31602022030327105001d10203562210034a500374221014422100a2221025eb510294221031f221039210001853500048a5000cf314032d360018c20402a020302bbf5401d431502b9350001035000223120171340022e104039b31403383300231360014a10200ed340001221303ae713011871301e410002dd31402c830502dc340036f100030c105006c10000c426003081050094b4001483050223104013220301a3100008c71002ab203001033003001050185330006c10301cd7200388203035e70400dc70501352600362b0300b52600371740021710401b036000ae330019720401e120302f6105005e1040374203015e350035620403bd221005b10301b1f430109221004961302a43400241350018c203020410401a2360023031402e91050362740011c102020a30303c3350030735101433400118103016f2030018331011d31401212030149202005eb30005e73002526100086314010b203004a10403b4350023c350004910403c1221025a20401333400328730004810401ed10403aeb5103a4102034d34003ac712028c360002d301000420301cd1000371350027920601e41050026221031b35000fc103019020400c310001e122101991000109203039210201d810500d272402bb102001620403711000376b400324203025ef53015d304028c30302c936001cd1040328100022231203c934003486150181321002f102016730402123040073260034d33002da22102f93500161361020b3510058b60001d650021d33002d833001b620301c2104026025000a5f5001cdb3001f0350001d1030337203026f3130118f53028622101b81050261303039c23000b2360033a303037735002593600322330036b10201b11050213330016ba12000d104029510501d23300104212008834001af221037d323028e10501f730401d8b1002c222101952030002105000110301e5b50039020300b0221031b30301a310502b8221028710501ed34002a3203013c360013c33000f134002e43600357100028010501a0221031131301e7350008836000d1304006b320028b330019910500e033002d0350003f304019620401513210264b0301aa20403a620300b5221037425001ea33002a1205037f2210225710016730501dc312013920303157250357a5100837250300a50037175001de203037020300cc20400aa103034435000497030352221018636101483030397213013226001a410000f7221002c32301e020301e4b20021c36002e736001781040264105009d10200c2a50025e1020214330001e312034320402c52030300b3101282030171360009310203ccb50030736100a510003a5303020a36001c2b30019b304034e204018231002382210328b400273204025210503ae10103ad102033174003ac10301b0350028ea5103a4100001d250003a705000c30403a410400ff361020b3410317330039f103004e340039e10301f7360036a33001581040398104022e000023e10501a23500094100008b202006db4001ac340017133001c0221022e1050118b51004e360026db30036275000f433001ac360004a70303ca22101c2b40014a1040387103011ca01033920502f9303028e1000295b020223105030310203007020143360006c102005ea12021b10503ac610022230401b8b03030f22103c831401eb314021710501e734001c0203005e750005e1030376103015c30603ba331013333003b63130133360005b1010371103027d304036f10500dc305036b1030121221003e26001673600263205035c3120396b500036715020410500d53050366103027d360022935101a4f0200cf3150362104015c3700386313030f203011c105011810103b320403a530500bd3120295b400197203036270301ca22101bd204004a103004910200aa7150027361013520300481030366a01034b10402b3301037c331029cb41022ea50010c10401ed10501ab360006d340005e3300346102015e34002472030002f04001271501e410100502040217a0101b0340033d1040223a51015e36000f622102f6a020010360035a22100fc1050231350038e30300aa71401ab30400aaf5401da20301b9340025b33001a2340026930401cd105013c350011fb030013b4002f42210203221035ea12033110401be704000b22100652210255330037c350004d34001e920301c2105018f303002731502a1203010d304001d10103cc73500b1204000db3001e4b30013220401ba10503cf304021f350010331400e3203002620301ef30301ba1000049100000d103033175001b1102019c221020830401d23500106330025eb41035c34000a5a010010304010d350001622100c210001802210295f13000210400ca221038636001e23100295340017a22103c336000c422101a410500d820300f133001a3102003822100cb1040250b51030810300d222102313030265204039fa5000ba22103b436000c310500c210401ce2210303104020320403c22210198105030010302bb100019210500ff35101b8100037533000233400064305031522103adb0301c322102c220403b12210329202013e720000b203002234000aa105020e33000a7102001334000a51050273221013f3300082221017810502792050212305025e10103c330401a8221022936103c7203011cf52009d104012e34000c9304028422101f73050158b200094105009310403ae103013c34003ac102005e100024833003b4304035e10000aab5200e1b50036b100025ea2103cc35003a410300ed36001ce2040333321016410501853600001a0100f52210303610023eb0300c935002e7340021f360037736002a43500264b0402062030158105003a305021c30301c32040106340039210302e022100aa6130040100007f1050279204007b33101ce2030083221022e10100a71000341360038710201baa500371b120246304032e221014a105010e35000b233001e57130348713006c104011f100011ca0303bb22100f9221017e350037610201b171302502400172221035836000a3b6101863510086315001a31502b936002da330038a221034436000a83120131105034b1000377304005e10502622210036b6103c9350002b203015a221005b1040133b50000c305025eb3002951040346a500178b20020410203aea4100f0303012c21202b9340033726002d431201d2360028e10402ff20401b1b51016b704017220503432210122105011f105017135001e52030328b30006cb4100003100192b30028710303173500387702035710202463240245331026320303da330027e1040118105005b10001e7330003410002c930300dc3600300b010337204004a10500e922100491050346103030370202957400039313010c10502f533001a020302a233002fa20403612040040102035835001e41020344304016b100026d104034920300bf72002a522100aaf5300583040188b6102c22030358304001e30401d810203621000371b500186314010d36000e422103b6312025e10400cf3130021303017933001cc203015b2040251203014335000ee10201edb4000583500111204025eb3102521030269b5002fd72402e5202005e74003c2203013335003a530600d4350003e205001722101ee330001d10400b23040369204018534002d43040110205000672400a3724003e20302ba22101b1103028c3040297260014d221026d100000d105037c360010730301f13130331b030106221017d203022e10300f135001ec313028710001b62210001104003f3500381360038133000b622102422030240301001db4200cb10502913200080250002c30303031030110204022310200c5105030010200c2105019910203d6104017e30301a4a510061710030370300a322100aa1000080221010e360037670302171030089221013d340006ca50018f350021f340031b340005ef5300c936003717300341305005eb0202e435003ad10000aa10100a7105020410300a510202593040154360014aa0102593300150361010c7020142b52018b203022e100009d10501d7204017d22100cc221008435000d4360017f213011c10002dd31500931050362b0202f02040174a610386312029e22103513300049f520223a410340100021233103ae10403ad10403ac104016f22100a5b030134203007930102a1260026470401ed75001ed7200006b610118f5403c83150348203039f104039e10401e4104038630402413400308a02001da500398105039b36102bb104033834002e4304011020301d810401186140392104000210001b1b41021c304039422100863610362a13018722100593400387104033db03037660102063130078221022eb1003ba30401d32030223100033631201df3300258360014836002d0340020a30500b830401c210001c21030264750003a360030a204011330401a9301006c105038022101523130299330016533001d5330026c221037d33000a633002aa330022eb200387a50027e10001b1f5301ba104004722102d5212037610401b810401a733001c920300ea20303711040368313036f102028f33001b1104036b104005b10500aaf430264b0203aeb40000df530140724028e1030316340024835002c7212036610400843600310305012b304007c2030287102009db20025d71501a41040310330036210500f1360035e10502be212037b310014d20300da314027e10301bf2210295100005230401eb31502b62030093a50005ba500357104002731403423030058360039a221006d35001dc3130048100019910401f034003d522101921040172203000c360010cb010216330034b105004a101010c1020049101034e212004810500972210188b60033f2040346104039d3010305202015b203004a70201d431403d9720025835003bf20302852030019221036a304026f31402903400241360011122100d4340010ca50000c303037c3400178103027420300cab41025e1030381350032db500339221036230300fa35002dc36003c936000341050006221019620601b0330003f360004d35003ba35000033100335221002f105033110501cf360036a350005022100bab4102ea203008835002f2203018422103a4720006cb200119205004621302c830603271040340b30032b22100fca0100aab42001d1050256203026935001ab3050380203017422103ab2030152312027f32001cf350015810300ed35003b6360031b360022e10203782130398a01011810003d12030053710033a3040192100021322102c6312
  | 7 => 0x2bb510032a21000010500176210031a0300121030026f100021603000b102000eb010006f54002aa210033605002ff640009504000da610003a21000cf010019a5000107600004f5400251050021f41001a4020006e420006f530021f540006500002310000124040009f4000241050003100002f6040033604001cf400031e060021a60002e6210004e410022706002ef540004f53001cf3000156210006b31003034000091010025b5200331060017a210019b400023105001cf52001ae5400332210032106000d6030025a21000c4000009702000e2020010105000650400277500024100000cf02001a1030031102002a6030005b40000d100001070400322210014b31000eb50002a604000e60300045040023b400019102001bf300008103001fb6200097010018a50000f102002b702000eb410003604001ce32001cf510026f3000124050006e30002e6040030106001f1000029730002f102001f621000610100125050012f03000d6210000e500021221002af5300163600011a5000095030013a6100242210009e52002eb600018a60002110500041020027f640033a61000e10400312210000f540032a610027b03001522100321000024a40000d105001cf310010b60002ca600019340001af1300201060021b40001f102001cf43002aa410018100000b1040019b60000fa51002e1060010303001e105000e7040021b510030b300023330002d106000ea510000f53001ce41001560500172030021b600018f610016304002c10600065030006e520004f40001ae4300161000025a60001af1200031030009502000c4040031204001410300045030006f500004e5100005040009f410012e01001c501002d203000910300156030025a410021b62001c500001ce40002ff54002b10600331000009e40001c402002a106001ce510029106002b60400326040026e200024a41001af42001d1050028106001361000271020012e43001af5400081050013b20001c1040027b500011b600008b5000121020019740000360600065020009404001a100001ae52002610500061000023b60000c4050006f410013710000e6040030b600011603002f60500045010006103000c505001cf100003605002b7030004f420020b600021f520006e200001b0500251060005a400000f0200041030021404001da50001cf20001a502000d604000fb40001be300018603002e100002f606002ef650016760001862100241060017100002aa610029a610015726001ce31001db600021a50001a40300331030026e40001ae12000640400005030032103002cb4000094050023106000ea610001a60002aa600024a60002f7240017a03002c7030012f520009505000ea500004404000fb60001a1050029b5000273500006f30001da40001af400003105002e724000d724000f10400191050013b40002d6210008b600018b520016b040001703000e702002bb60002f1000005b5000181050025a6100021040012f010023a600032b510012e320010100002bb61001ce54001bf400033a60001cf2100064050024a610005a5000221020025b300017606001f2210006f40002110600004000006505002fa21001be40002933000044050011a51001ae42001ce53002f603000d1040019330001cf420013b610026f200030b50002ab61001c4030000103000450500273030016a600020102000b103002ba020018b60001f106002bb410024603001e106002eb620012f43000940100053200014a4000161020026e5000312030026f500015106001b710002ea61002ea600011704002ba510001b60002d221002bb50001af5000116040024b400020703001ab200027b6000004040005a300018b500009e430030a60001ae15000eb60001be2000141050032b5000091020025b61001af32002640000331050022705000ea0200124000032102000df640013a300025b42001fe6000316060006401002a1020024b61001da600029103001ce20000130400311050018a21001ae14002a6010033621001af53002a703000e6020021f420012402002f621001a404002ba610010b03001d106001c0000012e0300081040004402000561000197300019f5200326210022100001c105002a704000f3300024a50002a70100227040023a500000405002ea210006e430012104002a7020030102000571000061020000505002f1050026e300015100001f605002ab51003140600336030033a210030760002070500307300004e43002ab41001760400017050021b61002510200041010009f520012f020029b60000ce400024621001ff620009e02002a60200241030014b40002ab600013a5000176050009e030011602002da60002e1020010b50000da60001ae30002b603001da610018221001fa600001760002ba410011b51001ff600009e3200111050021b41001ca50001070300101060009f51001ff650005a600025b510014a500025a500023b300025b41002c105001a1010024b600017603001be500001b03000db62001ce210011b500003104000fa500006f52002e2210024b510014b50001cf320024b410019106002ba60000f1050014f5300021030004f51002522100181060012f500009f310004500002db60002b104000ea600016303002d603001030400291000009f43002a1040012e540029105000d404001ab300006e320006f51002bb3100281040029a600000e430016b600027105001cf540009e410013b30000e105001935000103500004e31001db300004f520017102000d1020012e530012f420031a210015a210003221000c104000cf50001fb60002c100000b1050012403000d221001ff04000db60001ce420013a600005b300013b60001cf53002e60300081000027b4000251000027740001ae320006f310030b4000161060009501001bf200015102000ce020006f4300094000025104001af43002aa51002b2020032603001fe040004e300004f3200094020012f400009e51001ce100004f430006e410024104001c5040017221003310400141060013106002d60500321040004e4200091040006e500014b30003075000231020023b50001ae50002d604001fe61000eb61001af150011a600000a010006501002ab50001d1030021621002ba010025a40002ab2100197500025a51002ba500000f400000e020008106001c1010004502001ae530006402002cb03002fa03001af140006e510021b50001a500002ab310013a4000121050024a51000ea4100264050011702001f725002f104002bb01000440100011000018b510004e520030100000610400265050009e310018604000ce54000fb50001f604002cb500014a61000e7030021104001a5050026e10001f6030022703000410400211000009e50000130500167040016b0300193600006400000df240024b500006b410011a61002e104001f1050019b300015604001c5030000f4300191000014a300031604001ce5200041000025b3100277030000f0300117030012e02003110000111060014b6000101020005b20002c1040025b60003074000044000006e31001a1020009e54001fa210026f400031603001bf100009f21000cf03001ce300016b500003106002ba31000ce030004e3200103600019a40000f1060008b3000317260012f32000f7300009e530012e5000021050009f420018b62002b1030004e500019a610009403002a1030029104002ea52001c502002776000271040031725001d1040031f65002da210014a600011610001cf410006e54000e10600011020019760001a5040012f54001c1030006f21001ae13001c400000d106000d60500001040006f2000303600030330002aa500004e54000c105001f4060025a30000b10600117100004f120032b600006e530005b600006f420004f020000e03001db400012e42002cb600012f530006403000fa61002ff650025103001bf500006a500031a040032a500016350002d10000273400004e530004f41001af20001c40400057200004403002aa310012a0100241020003603002aa010010b040004e020009f02001db50000a1060015203001c100001410200125040025b4000231040033102000ce010009105001a50300201000009f03000fa6000321050010750002ab01001ae20001af520009f0100311060004f30001a1040000e40001ce50000f100003160500081020019104000cf400029b300025a310012e40001c4050021b0300181020002f530025b500000f010032a600021a21001cb10001c505002b7040009e0100301050024a21002f1060009f500021e5400256210000e540006105001b4000005a20002f221001a4050013a20001cb200021102002da0300316210016703001be10002e4040008b4000041050004e400000e53000cf54000eb51001ae400009e210000403002e1050009a500004a50002c3030009f32002d102001d100000df6500036210012503001a40000013600012e52002710000161050011b610013b50000d625002c102001cf50001af10002eb51000170400013030019b500003102001a501002b6020030350001c401000f1030006e400009f5400207040014100001410400167500000f50000c50400021060006e210021a40000da21000fb300029b40002ea500006b20002b1050033b600001b040006f320015606001af300004f50001ff61002a1050004e12002eb5000291020009e42001d1020015a03002f203001ce430009f53000ea01000ce50002810500237300004f310000e01001250200271060027360001c1020001106
  | 8 => 0xf400000f300000f520000e320000f510000f310000f430000e41000050100005000000e4000004020000e5100001040000f100000f200000e310000e540000f210000e530000f4200004030000e20000000000001050000a500000e210000f320000f540000e420000f530000e100000504000010100005030000e520000e3000005020000f4100001030000400000040400001000000e5000004050000b1000005050000b200000f5000004010000e430000102
  | _ => 0
def Z_U (s : ℕ) := bar 48 (Sgen 48 9 xs_U PT_U) NN_U (idxGen NN_U HT_U) id pool_U s
theorem z_U_0 : span (Z_U 0) 0 0 = true := rfl
theorem z_U_1 : span (Z_U 1) 0 0 = true := rfl
theorem z_U_2 : span (Z_U 2) 0 0 = true := rfl
theorem h_U_3_0 : span (Z_U 3) 2 0 = true := by decide +kernel
theorem z_U_3 : span (Z_U 3) 2 0 = true := h_U_3_0
theorem h_U_4_0 : span (Z_U 4) 12 0 = true := by decide +kernel
theorem h_U_4_12 : span (Z_U 4) 4 12 = true := by decide +kernel
theorem z_U_4 : span (Z_U 4) 16 0 = true := (@span_join (Z_U 4) 12 0 4 h_U_4_0 h_U_4_12)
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
theorem h_U_5_252 : span (Z_U 5) 8 252 = true := by decide +kernel
theorem z_U_5 : span (Z_U 5) 260 0 = true := (@span_join (Z_U 5) 132 0 128 (@span_join (Z_U 5) 60 0 72 (@span_join (Z_U 5) 24 0 36 (@span_join (Z_U 5) 12 0 12 h_U_5_0 h_U_5_12) (@span_join (Z_U 5) 12 24 24 h_U_5_24 (@span_join (Z_U 5) 12 36 12 h_U_5_36 h_U_5_48))) (@span_join (Z_U 5) 36 60 36 (@span_join (Z_U 5) 12 60 24 h_U_5_60 (@span_join (Z_U 5) 12 72 12 h_U_5_72 h_U_5_84)) (@span_join (Z_U 5) 12 96 24 h_U_5_96 (@span_join (Z_U 5) 12 108 12 h_U_5_108 h_U_5_120)))) (@span_join (Z_U 5) 60 132 68 (@span_join (Z_U 5) 24 132 36 (@span_join (Z_U 5) 12 132 12 h_U_5_132 h_U_5_144) (@span_join (Z_U 5) 12 156 24 h_U_5_156 (@span_join (Z_U 5) 12 168 12 h_U_5_168 h_U_5_180))) (@span_join (Z_U 5) 36 192 32 (@span_join (Z_U 5) 12 192 24 h_U_5_192 (@span_join (Z_U 5) 12 204 12 h_U_5_204 h_U_5_216)) (@span_join (Z_U 5) 12 228 20 h_U_5_228 (@span_join (Z_U 5) 12 240 8 h_U_5_240 h_U_5_252)))))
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
theorem h_U_6_912 : span (Z_U 6) 12 912 = true := by decide +kernel
theorem h_U_6_924 : span (Z_U 6) 12 924 = true := by decide +kernel
theorem h_U_6_936 : span (Z_U 6) 12 936 = true := by decide +kernel
theorem h_U_6_948 : span (Z_U 6) 12 948 = true := by decide +kernel
theorem h_U_6_960 : span (Z_U 6) 12 960 = true := by decide +kernel
theorem h_U_6_972 : span (Z_U 6) 12 972 = true := by decide +kernel
theorem h_U_6_984 : span (Z_U 6) 12 984 = true := by decide +kernel
theorem h_U_6_996 : span (Z_U 6) 12 996 = true := by decide +kernel
theorem h_U_6_1008 : span (Z_U 6) 12 1008 = true := by decide +kernel
theorem h_U_6_1020 : span (Z_U 6) 12 1020 = true := by decide +kernel
theorem h_U_6_1032 : span (Z_U 6) 12 1032 = true := by decide +kernel
theorem h_U_6_1044 : span (Z_U 6) 12 1044 = true := by decide +kernel
theorem h_U_6_1056 : span (Z_U 6) 12 1056 = true := by decide +kernel
theorem h_U_6_1068 : span (Z_U 6) 12 1068 = true := by decide +kernel
theorem h_U_6_1080 : span (Z_U 6) 12 1080 = true := by decide +kernel
theorem h_U_6_1092 : span (Z_U 6) 12 1092 = true := by decide +kernel
theorem h_U_6_1104 : span (Z_U 6) 12 1104 = true := by decide +kernel
theorem h_U_6_1116 : span (Z_U 6) 12 1116 = true := by decide +kernel
theorem h_U_6_1128 : span (Z_U 6) 12 1128 = true := by decide +kernel
theorem h_U_6_1140 : span (Z_U 6) 12 1140 = true := by decide +kernel
theorem h_U_6_1152 : span (Z_U 6) 12 1152 = true := by decide +kernel
theorem h_U_6_1164 : span (Z_U 6) 12 1164 = true := by decide +kernel
theorem h_U_6_1176 : span (Z_U 6) 12 1176 = true := by decide +kernel
theorem h_U_6_1188 : span (Z_U 6) 12 1188 = true := by decide +kernel
theorem h_U_6_1200 : span (Z_U 6) 12 1200 = true := by decide +kernel
theorem h_U_6_1212 : span (Z_U 6) 12 1212 = true := by decide +kernel
theorem h_U_6_1224 : span (Z_U 6) 12 1224 = true := by decide +kernel
theorem h_U_6_1236 : span (Z_U 6) 12 1236 = true := by decide +kernel
theorem h_U_6_1248 : span (Z_U 6) 12 1248 = true := by decide +kernel
theorem h_U_6_1260 : span (Z_U 6) 12 1260 = true := by decide +kernel
theorem h_U_6_1272 : span (Z_U 6) 12 1272 = true := by decide +kernel
theorem h_U_6_1284 : span (Z_U 6) 12 1284 = true := by decide +kernel
theorem h_U_6_1296 : span (Z_U 6) 12 1296 = true := by decide +kernel
theorem h_U_6_1308 : span (Z_U 6) 12 1308 = true := by decide +kernel
theorem h_U_6_1320 : span (Z_U 6) 12 1320 = true := by decide +kernel
theorem h_U_6_1332 : span (Z_U 6) 12 1332 = true := by decide +kernel
theorem z_U_6 : span (Z_U 6) 1344 0 = true := (@span_join (Z_U 6) 672 0 672 (@span_join (Z_U 6) 336 0 336 (@span_join (Z_U 6) 168 0 168 (@span_join (Z_U 6) 84 0 84 (@span_join (Z_U 6) 36 0 48 (@span_join (Z_U 6) 12 0 24 h_U_6_0 (@span_join (Z_U 6) 12 12 12 h_U_6_12 h_U_6_24)) (@span_join (Z_U 6) 24 36 24 (@span_join (Z_U 6) 12 36 12 h_U_6_36 h_U_6_48) (@span_join (Z_U 6) 12 60 12 h_U_6_60 h_U_6_72))) (@span_join (Z_U 6) 36 84 48 (@span_join (Z_U 6) 12 84 24 h_U_6_84 (@span_join (Z_U 6) 12 96 12 h_U_6_96 h_U_6_108)) (@span_join (Z_U 6) 24 120 24 (@span_join (Z_U 6) 12 120 12 h_U_6_120 h_U_6_132) (@span_join (Z_U 6) 12 144 12 h_U_6_144 h_U_6_156)))) (@span_join (Z_U 6) 84 168 84 (@span_join (Z_U 6) 36 168 48 (@span_join (Z_U 6) 12 168 24 h_U_6_168 (@span_join (Z_U 6) 12 180 12 h_U_6_180 h_U_6_192)) (@span_join (Z_U 6) 24 204 24 (@span_join (Z_U 6) 12 204 12 h_U_6_204 h_U_6_216) (@span_join (Z_U 6) 12 228 12 h_U_6_228 h_U_6_240))) (@span_join (Z_U 6) 36 252 48 (@span_join (Z_U 6) 12 252 24 h_U_6_252 (@span_join (Z_U 6) 12 264 12 h_U_6_264 h_U_6_276)) (@span_join (Z_U 6) 24 288 24 (@span_join (Z_U 6) 12 288 12 h_U_6_288 h_U_6_300) (@span_join (Z_U 6) 12 312 12 h_U_6_312 h_U_6_324))))) (@span_join (Z_U 6) 168 336 168 (@span_join (Z_U 6) 84 336 84 (@span_join (Z_U 6) 36 336 48 (@span_join (Z_U 6) 12 336 24 h_U_6_336 (@span_join (Z_U 6) 12 348 12 h_U_6_348 h_U_6_360)) (@span_join (Z_U 6) 24 372 24 (@span_join (Z_U 6) 12 372 12 h_U_6_372 h_U_6_384) (@span_join (Z_U 6) 12 396 12 h_U_6_396 h_U_6_408))) (@span_join (Z_U 6) 36 420 48 (@span_join (Z_U 6) 12 420 24 h_U_6_420 (@span_join (Z_U 6) 12 432 12 h_U_6_432 h_U_6_444)) (@span_join (Z_U 6) 24 456 24 (@span_join (Z_U 6) 12 456 12 h_U_6_456 h_U_6_468) (@span_join (Z_U 6) 12 480 12 h_U_6_480 h_U_6_492)))) (@span_join (Z_U 6) 84 504 84 (@span_join (Z_U 6) 36 504 48 (@span_join (Z_U 6) 12 504 24 h_U_6_504 (@span_join (Z_U 6) 12 516 12 h_U_6_516 h_U_6_528)) (@span_join (Z_U 6) 24 540 24 (@span_join (Z_U 6) 12 540 12 h_U_6_540 h_U_6_552) (@span_join (Z_U 6) 12 564 12 h_U_6_564 h_U_6_576))) (@span_join (Z_U 6) 36 588 48 (@span_join (Z_U 6) 12 588 24 h_U_6_588 (@span_join (Z_U 6) 12 600 12 h_U_6_600 h_U_6_612)) (@span_join (Z_U 6) 24 624 24 (@span_join (Z_U 6) 12 624 12 h_U_6_624 h_U_6_636) (@span_join (Z_U 6) 12 648 12 h_U_6_648 h_U_6_660)))))) (@span_join (Z_U 6) 336 672 336 (@span_join (Z_U 6) 168 672 168 (@span_join (Z_U 6) 84 672 84 (@span_join (Z_U 6) 36 672 48 (@span_join (Z_U 6) 12 672 24 h_U_6_672 (@span_join (Z_U 6) 12 684 12 h_U_6_684 h_U_6_696)) (@span_join (Z_U 6) 24 708 24 (@span_join (Z_U 6) 12 708 12 h_U_6_708 h_U_6_720) (@span_join (Z_U 6) 12 732 12 h_U_6_732 h_U_6_744))) (@span_join (Z_U 6) 36 756 48 (@span_join (Z_U 6) 12 756 24 h_U_6_756 (@span_join (Z_U 6) 12 768 12 h_U_6_768 h_U_6_780)) (@span_join (Z_U 6) 24 792 24 (@span_join (Z_U 6) 12 792 12 h_U_6_792 h_U_6_804) (@span_join (Z_U 6) 12 816 12 h_U_6_816 h_U_6_828)))) (@span_join (Z_U 6) 84 840 84 (@span_join (Z_U 6) 36 840 48 (@span_join (Z_U 6) 12 840 24 h_U_6_840 (@span_join (Z_U 6) 12 852 12 h_U_6_852 h_U_6_864)) (@span_join (Z_U 6) 24 876 24 (@span_join (Z_U 6) 12 876 12 h_U_6_876 h_U_6_888) (@span_join (Z_U 6) 12 900 12 h_U_6_900 h_U_6_912))) (@span_join (Z_U 6) 36 924 48 (@span_join (Z_U 6) 12 924 24 h_U_6_924 (@span_join (Z_U 6) 12 936 12 h_U_6_936 h_U_6_948)) (@span_join (Z_U 6) 24 960 24 (@span_join (Z_U 6) 12 960 12 h_U_6_960 h_U_6_972) (@span_join (Z_U 6) 12 984 12 h_U_6_984 h_U_6_996))))) (@span_join (Z_U 6) 168 1008 168 (@span_join (Z_U 6) 84 1008 84 (@span_join (Z_U 6) 36 1008 48 (@span_join (Z_U 6) 12 1008 24 h_U_6_1008 (@span_join (Z_U 6) 12 1020 12 h_U_6_1020 h_U_6_1032)) (@span_join (Z_U 6) 24 1044 24 (@span_join (Z_U 6) 12 1044 12 h_U_6_1044 h_U_6_1056) (@span_join (Z_U 6) 12 1068 12 h_U_6_1068 h_U_6_1080))) (@span_join (Z_U 6) 36 1092 48 (@span_join (Z_U 6) 12 1092 24 h_U_6_1092 (@span_join (Z_U 6) 12 1104 12 h_U_6_1104 h_U_6_1116)) (@span_join (Z_U 6) 24 1128 24 (@span_join (Z_U 6) 12 1128 12 h_U_6_1128 h_U_6_1140) (@span_join (Z_U 6) 12 1152 12 h_U_6_1152 h_U_6_1164)))) (@span_join (Z_U 6) 84 1176 84 (@span_join (Z_U 6) 36 1176 48 (@span_join (Z_U 6) 12 1176 24 h_U_6_1176 (@span_join (Z_U 6) 12 1188 12 h_U_6_1188 h_U_6_1200)) (@span_join (Z_U 6) 24 1212 24 (@span_join (Z_U 6) 12 1212 12 h_U_6_1212 h_U_6_1224) (@span_join (Z_U 6) 12 1236 12 h_U_6_1236 h_U_6_1248))) (@span_join (Z_U 6) 36 1260 48 (@span_join (Z_U 6) 12 1260 24 h_U_6_1260 (@span_join (Z_U 6) 12 1272 12 h_U_6_1272 h_U_6_1284)) (@span_join (Z_U 6) 24 1296 24 (@span_join (Z_U 6) 12 1296 12 h_U_6_1296 h_U_6_1308) (@span_join (Z_U 6) 12 1320 12 h_U_6_1320 h_U_6_1332)))))))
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
theorem h_U_7_504 : span (Z_U 7) 12 504 = true := by decide +kernel
theorem h_U_7_516 : span (Z_U 7) 12 516 = true := by decide +kernel
theorem h_U_7_528 : span (Z_U 7) 12 528 = true := by decide +kernel
theorem h_U_7_540 : span (Z_U 7) 12 540 = true := by decide +kernel
theorem h_U_7_552 : span (Z_U 7) 12 552 = true := by decide +kernel
theorem h_U_7_564 : span (Z_U 7) 12 564 = true := by decide +kernel
theorem h_U_7_576 : span (Z_U 7) 12 576 = true := by decide +kernel
theorem h_U_7_588 : span (Z_U 7) 12 588 = true := by decide +kernel
theorem h_U_7_600 : span (Z_U 7) 12 600 = true := by decide +kernel
theorem h_U_7_612 : span (Z_U 7) 12 612 = true := by decide +kernel
theorem h_U_7_624 : span (Z_U 7) 12 624 = true := by decide +kernel
theorem h_U_7_636 : span (Z_U 7) 12 636 = true := by decide +kernel
theorem h_U_7_648 : span (Z_U 7) 12 648 = true := by decide +kernel
theorem h_U_7_660 : span (Z_U 7) 12 660 = true := by decide +kernel
theorem h_U_7_672 : span (Z_U 7) 12 672 = true := by decide +kernel
theorem h_U_7_684 : span (Z_U 7) 12 684 = true := by decide +kernel
theorem h_U_7_696 : span (Z_U 7) 12 696 = true := by decide +kernel
theorem h_U_7_708 : span (Z_U 7) 12 708 = true := by decide +kernel
theorem h_U_7_720 : span (Z_U 7) 12 720 = true := by decide +kernel
theorem h_U_7_732 : span (Z_U 7) 12 732 = true := by decide +kernel
theorem h_U_7_744 : span (Z_U 7) 12 744 = true := by decide +kernel
theorem h_U_7_756 : span (Z_U 7) 12 756 = true := by decide +kernel
theorem h_U_7_768 : span (Z_U 7) 12 768 = true := by decide +kernel
theorem h_U_7_780 : span (Z_U 7) 12 780 = true := by decide +kernel
theorem h_U_7_792 : span (Z_U 7) 12 792 = true := by decide +kernel
theorem h_U_7_804 : span (Z_U 7) 12 804 = true := by decide +kernel
theorem h_U_7_816 : span (Z_U 7) 12 816 = true := by decide +kernel
theorem h_U_7_828 : span (Z_U 7) 12 828 = true := by decide +kernel
theorem h_U_7_840 : span (Z_U 7) 12 840 = true := by decide +kernel
theorem h_U_7_852 : span (Z_U 7) 12 852 = true := by decide +kernel
theorem h_U_7_864 : span (Z_U 7) 12 864 = true := by decide +kernel
theorem h_U_7_876 : span (Z_U 7) 12 876 = true := by decide +kernel
theorem h_U_7_888 : span (Z_U 7) 12 888 = true := by decide +kernel
theorem h_U_7_900 : span (Z_U 7) 12 900 = true := by decide +kernel
theorem h_U_7_912 : span (Z_U 7) 12 912 = true := by decide +kernel
theorem h_U_7_924 : span (Z_U 7) 12 924 = true := by decide +kernel
theorem h_U_7_936 : span (Z_U 7) 12 936 = true := by decide +kernel
theorem h_U_7_948 : span (Z_U 7) 12 948 = true := by decide +kernel
theorem h_U_7_960 : span (Z_U 7) 12 960 = true := by decide +kernel
theorem h_U_7_972 : span (Z_U 7) 12 972 = true := by decide +kernel
theorem h_U_7_984 : span (Z_U 7) 4 984 = true := by decide +kernel
theorem z_U_7 : span (Z_U 7) 988 0 = true := (@span_join (Z_U 7) 492 0 496 (@span_join (Z_U 7) 240 0 252 (@span_join (Z_U 7) 120 0 120 (@span_join (Z_U 7) 60 0 60 (@span_join (Z_U 7) 24 0 36 (@span_join (Z_U 7) 12 0 12 h_U_7_0 h_U_7_12) (@span_join (Z_U 7) 12 24 24 h_U_7_24 (@span_join (Z_U 7) 12 36 12 h_U_7_36 h_U_7_48))) (@span_join (Z_U 7) 24 60 36 (@span_join (Z_U 7) 12 60 12 h_U_7_60 h_U_7_72) (@span_join (Z_U 7) 12 84 24 h_U_7_84 (@span_join (Z_U 7) 12 96 12 h_U_7_96 h_U_7_108)))) (@span_join (Z_U 7) 60 120 60 (@span_join (Z_U 7) 24 120 36 (@span_join (Z_U 7) 12 120 12 h_U_7_120 h_U_7_132) (@span_join (Z_U 7) 12 144 24 h_U_7_144 (@span_join (Z_U 7) 12 156 12 h_U_7_156 h_U_7_168))) (@span_join (Z_U 7) 24 180 36 (@span_join (Z_U 7) 12 180 12 h_U_7_180 h_U_7_192) (@span_join (Z_U 7) 12 204 24 h_U_7_204 (@span_join (Z_U 7) 12 216 12 h_U_7_216 h_U_7_228))))) (@span_join (Z_U 7) 120 240 132 (@span_join (Z_U 7) 60 240 60 (@span_join (Z_U 7) 24 240 36 (@span_join (Z_U 7) 12 240 12 h_U_7_240 h_U_7_252) (@span_join (Z_U 7) 12 264 24 h_U_7_264 (@span_join (Z_U 7) 12 276 12 h_U_7_276 h_U_7_288))) (@span_join (Z_U 7) 24 300 36 (@span_join (Z_U 7) 12 300 12 h_U_7_300 h_U_7_312) (@span_join (Z_U 7) 12 324 24 h_U_7_324 (@span_join (Z_U 7) 12 336 12 h_U_7_336 h_U_7_348)))) (@span_join (Z_U 7) 60 360 72 (@span_join (Z_U 7) 24 360 36 (@span_join (Z_U 7) 12 360 12 h_U_7_360 h_U_7_372) (@span_join (Z_U 7) 12 384 24 h_U_7_384 (@span_join (Z_U 7) 12 396 12 h_U_7_396 h_U_7_408))) (@span_join (Z_U 7) 36 420 36 (@span_join (Z_U 7) 12 420 24 h_U_7_420 (@span_join (Z_U 7) 12 432 12 h_U_7_432 h_U_7_444)) (@span_join (Z_U 7) 12 456 24 h_U_7_456 (@span_join (Z_U 7) 12 468 12 h_U_7_468 h_U_7_480)))))) (@span_join (Z_U 7) 252 492 244 (@span_join (Z_U 7) 120 492 132 (@span_join (Z_U 7) 60 492 60 (@span_join (Z_U 7) 24 492 36 (@span_join (Z_U 7) 12 492 12 h_U_7_492 h_U_7_504) (@span_join (Z_U 7) 12 516 24 h_U_7_516 (@span_join (Z_U 7) 12 528 12 h_U_7_528 h_U_7_540))) (@span_join (Z_U 7) 24 552 36 (@span_join (Z_U 7) 12 552 12 h_U_7_552 h_U_7_564) (@span_join (Z_U 7) 12 576 24 h_U_7_576 (@span_join (Z_U 7) 12 588 12 h_U_7_588 h_U_7_600)))) (@span_join (Z_U 7) 60 612 72 (@span_join (Z_U 7) 24 612 36 (@span_join (Z_U 7) 12 612 12 h_U_7_612 h_U_7_624) (@span_join (Z_U 7) 12 636 24 h_U_7_636 (@span_join (Z_U 7) 12 648 12 h_U_7_648 h_U_7_660))) (@span_join (Z_U 7) 36 672 36 (@span_join (Z_U 7) 12 672 24 h_U_7_672 (@span_join (Z_U 7) 12 684 12 h_U_7_684 h_U_7_696)) (@span_join (Z_U 7) 12 708 24 h_U_7_708 (@span_join (Z_U 7) 12 720 12 h_U_7_720 h_U_7_732))))) (@span_join (Z_U 7) 120 744 124 (@span_join (Z_U 7) 60 744 60 (@span_join (Z_U 7) 24 744 36 (@span_join (Z_U 7) 12 744 12 h_U_7_744 h_U_7_756) (@span_join (Z_U 7) 12 768 24 h_U_7_768 (@span_join (Z_U 7) 12 780 12 h_U_7_780 h_U_7_792))) (@span_join (Z_U 7) 24 804 36 (@span_join (Z_U 7) 12 804 12 h_U_7_804 h_U_7_816) (@span_join (Z_U 7) 12 828 24 h_U_7_828 (@span_join (Z_U 7) 12 840 12 h_U_7_840 h_U_7_852)))) (@span_join (Z_U 7) 60 864 64 (@span_join (Z_U 7) 24 864 36 (@span_join (Z_U 7) 12 864 12 h_U_7_864 h_U_7_876) (@span_join (Z_U 7) 12 888 24 h_U_7_888 (@span_join (Z_U 7) 12 900 12 h_U_7_900 h_U_7_912))) (@span_join (Z_U 7) 36 924 28 (@span_join (Z_U 7) 12 924 24 h_U_7_924 (@span_join (Z_U 7) 12 936 12 h_U_7_936 h_U_7_948)) (@span_join (Z_U 7) 12 960 16 h_U_7_960 (@span_join (Z_U 7) 12 972 4 h_U_7_972 h_U_7_984)))))))
theorem h_U_8_0 : span (Z_U 8) 12 0 = true := by decide +kernel
theorem h_U_8_12 : span (Z_U 8) 12 12 = true := by decide +kernel
theorem h_U_8_24 : span (Z_U 8) 12 24 = true := by decide +kernel
theorem h_U_8_36 : span (Z_U 8) 12 36 = true := by decide +kernel
theorem h_U_8_48 : span (Z_U 8) 4 48 = true := by decide +kernel
theorem z_U_8 : span (Z_U 8) 52 0 = true := (@span_join (Z_U 8) 24 0 28 (@span_join (Z_U 8) 12 0 12 h_U_8_0 h_U_8_12) (@span_join (Z_U 8) 12 24 16 h_U_8_24 (@span_join (Z_U 8) 12 36 4 h_U_8_36 h_U_8_48)))
theorem h_U_9_0 : span (Z_U 9) 1 0 = true := by decide +kernel
theorem z_U_9 : span (Z_U 9) 1 0 = true := h_U_9_0
theorem base_U : ∀ s : ℕ, HasCircuitSize 6 f_U s → 10 ≤ s := by
  refine prove_base 6 48 9 f_U rows_U xs_U pool_U NN_U HT_U PT_U
    ⟨pt 6 0, pt 6 6, by decide +kernel⟩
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

theorem lowerAll (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574039148041163454298204454912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  obtain ⟨s0, hs0, q0⟩ := q70 6 (fun x : Fin 7 → Bool => (340282365574039148041163454298204454912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 2 true t
    ⟨asg 7 10, by decide +kernel⟩ ⟨asg 7 4, asg 7 14, by decide +kernel⟩ h
  have m0 := yn (![0, 1, 0, 2, 3, 4, 5] : Fin 7 → Fin 6) _ s0 q0
  have e0 : (fun x : Fin 6 → Bool => (fun x : Fin 7 → Bool => (fun x : Fin 7 → Bool => (340282365574039148041163454298204454912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x 2 true)) (x ∘ (![0, 1, 0, 2, 3, 4, 5] : Fin 7 → Fin 6))) = (fun x : Fin 6 → Bool => (18446461486335324352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by decide +kernel
  rw [e0] at m0
  have hl := Leaf927.base_U s0 m0
  omega

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.V_meta_109714__k11

theorem PEqualNP.Outside.V_meta_109714__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574039148041163454298204454912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574039148041163454298204454912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_109714__k11.C, by simp [PEqualNP.Outside.V_meta_109714__k11.C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_109714__k11.lowerAll⟩
