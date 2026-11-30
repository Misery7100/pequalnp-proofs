import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112838__k11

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

def f_U : BFn 6 := fun x : Fin 6 → Bool => (18445890856847147008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows_U : List ℕ := [11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 41, 42, 42, 42, 48, 48, 48, 49, 49, 49, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 56, 27, 29, 57, 27, 30, 58, 50, 43, 51, 44, 52, 45, 53, 46, 54, 47, 55, 44, 56, 43, 45, 57, 43, 46, 58, 50, 52, 56, 51, 53, 57]
def xs_U : List ℕ := [0xe0f3331e666ccf81cccc3999b33, 0x2793c3f2787f0c0e0f0fc1e1fc3, 0x4927fc24ff8ff0000ff001fe3fc, 0x93fd557faaaffc0ff001fe003ff, 0xfe4aaafffff557f00001ffffc00, 0xffffffc9555aabfffffe0000000]
def pool_U : List ℕ := [0xb41c024380e45f, 0x241309c420dc50, 0xb03309c391104c, 0x980804c6a1143b, 0xb00405c5f0e05e, 0x682f0245413440, 0x5c3302c361004c, 0x68110c46713043, 0x181a0bc4c0e438, 0x48310684014444, 0xd41a0604c0d840]
def NN_U : ℕ → ℕ
  | 3 => 0x8
  | 4 => 0x4a
  | 5 => 0x1f1
  | 6 => 0x652
  | 7 => 0x40d
  | 8 => 0x35
  | 9 => 0x1
  | _ => 0
def HT_U : ℕ → ℕ
  | 3 => 0xd618dabf8f9b75d189384a2e809568d571dbe0e956af563122ca89c407337020
  | 4 => 0xfde35700f5f53b8bf20f7510e4f9eb81e2f6741fe2a9acfae05cbe92de59610ddafffca1d9773101d221e3a4cff1a35bcf31eb41ca92c0a1c7b9f4a8c5823e72bdd52553b7299857b5c2750fb2320e73abe6ebd5a9c6ea29a68799c2a64efd43a35d111fa08c3b3f9fdb14cc99782b4597803af39343a3769157bf518694efaf857a54147f6455a27ca4a2597b720359784c52df76149ca975ccd69c7074929f6b2a90e6664a51cb6320b74e60e4c2385d04d6b45c8ccb0a59f14bec5621f29654251de34f7a990c4d6d2be74c979ab44812992a479b46804774b95747508ba041ea1d883c02d75338a3699737274de636bdb78b31bb0424299c7b1028e4d2cf23b27f2a1e43426b1b76c0de169a7a8f123e66c108732d5907c8a7440603c14900d31de90091052a
  | 5 => 0xff27fcf7fed7759ffe298211fd49c5d1fcf47b57fcd44b1afccc93c8fc677189fbbb30d8fb7de823fb5ef72ffb1625d6fb0cf4bdfae133f2fa065d90f8be659bf81f1027f7dc639ff7b3bb0ff77fc5e1f6007bd2f5f53b8bf5951b34f548fb5df43240e0f3da8f39f3c0c145f3682a53f3174c05f2be2bfdf28804bcf209c426f18f969ef0b04f7ff09c278df03312f7efa5bb42efa30b60ef4532a9ee62af60edd712e1ed364b19ecae73bceb928708eb4d2ddeeb47863fe9dc483fe9a4ce42e8c2c48ee8a9198fe8a56c59e7422401e5e5c4d8e59dc57fe543acf0e5356272e5120f31e44ddc1fe32b5891e310998de2ef35b6e15719afe147f777e1452763e13ac033e0b5f83fdf7f0148dd9b2b83dd7a2749dd72c058dc93343bdc64e848dc3fb9dadc3b9617db370649dabef50bda80dd4eda6e9cabd8f61f86d84dc9ebd82c6614d82975c5d74eead6d6f11c35d6d2007ed50659dcd4b2e75bd4979242d4197eb0d3b4abb5d31f6d31d2f5a653d2a76187d1dfebc2d1ca5567d163ace6ceb13a20ce51121bce197c7ece18aa3ccdc82ad9cc08b91fcbd27ddacb9b69a1cab77980ca89ce86ca67e40cca3fb460ca32b18cc9f0ee4fc9d14a43c8599433c6e397c8c6174f56c5b84f64c5823e72c55102ddc53f1b61c474c625c4432976c2f61dc3c2c2bd6ec1b88ce0c174bb66c109d954c0fb37f4c0a08eedbfbbfeacbf96f65cbf564e72be51cbf7be4c17b3bd6b221dbcee2a1ebc0f71cabb81f693b959fe61b91b3fafb8f0353bb8c67807b8a7f5b4b858f6bab8139d36b708afdeb6cf26e8b69ec54db68591a8b538099bb536116bb4c768fbb42112a9b40dd8c9b364826db323cb70b2e0a4cab2d414d3b21d6dd0b14405f4b122dfbdb015dd57af077cc5aebe0014ae684b5cae314534ae10bcf6ade88d91ad944ee6ad85940fad655eddad40aca6ad059ef7acf866a7acd84e08abf15566ab70b47caaf174b3aadd7d64aa7539f9a9ee4361a9725ebea8593c07a7ae89a6a72a2569a6d6f330a68799c2a624fca9a5ad5ed7a4fb734ea4ea4fa6a3cfaf3ca31a62f3a2ed6250a2eb9208a2ca4570a1fc69c4a17e9c6fa16eeadca12e85c4a10d33efa0ddaf53a0d641afa0ade4da9f1eae2d9e3884489d40d1f39d09c07a9ca357679c8941f49b84cbb19ab1a40499b0cf12994ecaf89804855597d482389778c00f97522e01971bb79596dd3c1196ac1b3a95759071950783699478acbe945dd8e893f3e4ca93bdb6c8934354bc92d9a3d191fcacba9160b9a09094eb988f7982a28ee6a8d88eb0658a8e0c85808d337f228cf351e28ce57c0a8caa98a48c9daae58bfeab538bc964808b6e6ac98ad9f1368ac0c28f8aa7b66f89bc9f9f88e18ef8882a248787837a6c876878c985b025bb84e101f184c35cd984b59d9484864e328477d82183ec1b10827fcc61825c4c5881cf062b8134378c7ee88f617e8ddc577e1aa03b7d5ede837d5b05fc7cf488f97c6dc07a7aea71df7a411ccd797b845b787f46527708bb9276998a0f754b0d8d74b2a7f1744bbf6673cb0cb5739a9ed5738f97cf7357556672fb11cd715d84927156a227714af05071148389710a1edc70474f8e6bd6ba6d6b1b7cb96a5da82369a394cc681eb17c67badc656624ba4666086e3f65ac214164c10fc764a59fa56420917e6390f9d96350ffdd62d1f7fe61ddd491618e412b616a1007612891ec60c158ad607f1ca45ffe0f155ffc736e5e45ff9c5e2d56d95e1990065d804c0e5d4f73945c70bbc75c39f9655b7a7f285a50e5fa59eabe5459110aa15867a65d5840e7dd57aa73ff56b75ae0559ab8d1545a914654505fc0536886f952eb129f52ea96e852bf706952967c13511a932350712edf4fb10c644f85278c4edefa2e4dae86924c34f0564bdeda784bbd76a94b244c144aed620549e1292f48e1321847ae15cc478cb1f546be8e764619f774454c81c344678a15438dcfdb43110d6c420eac4c420792ee4187806f40e732b44076abec401df14d4003f2df3f42c3c13f0649f93dd8699c3db43be53d83d6493d77da413d3cf6db3cecd25a3c00c9003ab5280d3a8131f33a7de3763a0a03813973ed2f384e3dca3807875c37ffc9b337b9a12737b7c75236c4b0cd35d5324435c387a23555bb1035352119350b674d34b14ebe3480b79a330a2c9232f56fb732e83b6832d84c0d327e3b5b3213e25e31f43e7a31eb99493020118c2fbe62512edad3652eacfe722c6ba31c2b4d2ca42b36f2682b33a74d2ab52bfb2a12e95029ee7f1c29ca0a8f28f96cce2847ffd0280d1c6a27d9628a27bb6bb9279824352729608e26f29333244412be2325464f229f4c2321de131221d92919215f8f89214d8d9020b2db0b2072d7961ff75a771fe180ab1f73d1441f5019ae1f381c671e9d8ac41d85302e1d4a4cc81cdbaf521cd292931baddaf01b0905ab1aadc6731a162f6f19f7705419eab43119d585da19887f3f1981431c197d240119465aca1937367a18b10fb317d094a1171ed75516ab03a9169062e815de13f015cd371c1528a68015260256150aa79913a405a8139e76c4127897c61273d2b012012edb11fc6e3e108ed1a510777b22102da410100e30bb0faaf4340f1fd9ab0eba545f0d8a8d2e0c1861ec0a21a93f09cc7da3097ae5af095e39f80888e17d0852947808200eea07bd64d8075a3ba306879b7a067e007f060c671b056fcb4d055d12c0040e515903b975be03a9c812038135420375b4720369fe670366223e02df62ee02c7e5d7024081e1
  | 6 => 0xffcd6a3dffba79b9ffb584daff873b49ff7f97b8fef4cf25fef27829feb6910afeb6198efe85bcd6fe5bf694fe1a253afdd2611bfd8d2eb6fd432831fd1e448afd04abbffcf17e2dfcdf1085fcc4d8e7fcac276dfca1846afc5bef10fc4b5b8efc4010f3fc199c47fc0aca20fbcabc38fbbb7214fbaeddf6fba042b6fb7562c0fb5ef72ffb47ce0afb35fe09fb111c59fae91c0ffa83c8d9fa3bfb76fa3b1adafa2dea14fa2086e3fa17d2dbf9e99e02f9d964b2f9a92220f9a22cf4f98ae525f96408b3f8e5aa3bf8e4027ff8b13bc6f857e4e5f857e092f7ebc6b3f7c5aecbf7c15debf7ba8d0af7b90a65f7aef1abf78a31e6f7652d60f7594f8cf7558b2cf74716fbf7118150f70aa516f6ecd2c5f6777ebef66271a8f660f718f60f7c44f5bafddef5b97dcdf52ebff8f4d11ee6f4c7b3d2f4c46ba7f4b93dc1f4b0e70ff46dea0ff44c0ca0f44a3338f42d80b0f412acecf3fc73fcf3ed8b17f3e25af2f39af91ff38347d4f361f9fdf2cf85ecf2b9f21cf28856f7f26f13a3f23baa1af22eae8bf220eed5f1d73f63f18426c7f144e437f13cecfcf135925ef10df47ef0f2d2cff09c278df09867b8f09137e2f07ee729f0771b96f0640b45f05ec338f03a4e11f0383150f0044b75efe73a65efccccc4ef9e1c59ef930762ef792bd4ef471b55eedf1723eed95085eeca94b7ee96da8aee968a00ee5c05dbee2fc707ee24bd6dee1e792bedae33c9ed9510f0ed905b24ed674bc5ed50fa3ced35ee99ed2bcbd3ece28894eccc3f6aecc51608ecada14aecabdfa5ec9d086bec9bf4c3ec37370bec0c2baeebca36c9eb3c2f80ea83a18dea82826dea547ad4e9fbd6dde9995552e9848f9ce97a0972e9729c0ce94763eae849a032e7b37a98e7ac4401e76bf3a8e74a2132e72c6bb9e724b559e70a5d5fe6daefafe6bd9740e662e8bfe63bd65ce630032de62f5b89e60b8ea0e6080095e5e141e8e5dafa79e58338a1e53a51d0e5399a19e536e700e511ecfae50ff777e50824f0e4f0ac72e4d934e7e4d802e7e4b2b197e4884417e45f71dce45dae8ee41d82fae3fa29ebe3f57fb4e3d0fd6fe3cbcd71e3b5cfcae39c0ea1e398bb06e37780b5e32b5891e319a27ce283bf56e21ccfbbe1e91003e19807c7e195145fe18c55f0e15719afe1446d52e10da28ae108d679e0e634c8e0d3b87be0a167d4e0986457e03ff884df57097cdf1e58dedeff1d59ded24188dece2ce7decc998bde4ac93ade3947f9de34f961de1aad2addff8f2dddde0124dd1da59fdd0a18c0dcfed41adcc14c60dcb363b2dca45b73dc3f50c3dc3c846cdc3b2cb6dc18200ddc0c14a8dc05b7eddbb55555db79a078db5ce259db513ab4db370649db23d5b7db1e7246db001d8fdac82224dac6f9bada9f0dc3da6cd526da57df60da2ddcd0d9c373f0d9ab9056d9446389d8fe85dfd8f30028d8ee9ebad8d91b47d8d434a5d8c23216d8af4a78d8a5ccced897b17fd88109f9d87d67acd851855dd7fc4205d7c22244d7a8d7a8d6d34e61d6928437d67c3715d65ad33ed633255fd62b0bb8d624ab9bd5c664c3d5ac5a52d578ba8bd56863ffd5113c61d4e70545d4d59bf7d4784107d464e844d4609619d45165ccd447ed56d4172d71d415acddd409c9e9d3e0140ed392657dd381dfddd35b969ad30a44b5d2a40225d2a36a1fd266596bd246c24fd23ee1d6d2257a0ed21f3a31d1ba19e2d1b5e113d1a9090ed1a5245fd1a10a9fd18dbccfd1551513d142e84bd1099065d1051092d0f52388d0e9ddafd0c2a102d0c08244d0851f8fd07129a3d0540bcdd03dd90ecfdbf73ecf6d2220cf197138cf180355cec6040bce823cdace51121bce2bcf18cdf98e5dcdccc25dcdbe517dcd9b6249cd90d934cd5c1ef1cd41831ccd3fb7baccb3431ccc83eebfcc7fb08ecc130eb5cbca882ccbc376e6cbb8cc7bcb818475cb80f350cb3f0648cb318cd2cb19bd9ecab72ac6ca700a87c98ce775c9831d76c95a4de3c93ce2e2c9000e1ac8f41a52c8d48faac8ad4daec8824d7dc84355f8c810da76c80150f4c7e612f3c7d58dfac7ac5defc79171efc7717a89c73983b6c7238edac70ca9fbc703e6d7c6caed2dc6b29e37c68bc55cc65f7580c64abee6c6266debc6243b94c5b1101bc52c4827c505b6e9c4b0e2bfc47d2cc3c4577e2dc41e6eaec406533ac3facee7c3ceab6ec38fab2cc3859dfdc37f7007c36f2237c300d609c2e240d3c2a0ec4cc29247d3c271e0b1c256caeec2492f23c2335518c1fd4604c1f85213c1bf53a1c1b28eebc1481da2c13ee291c13e23e5c1295652c105d439c0db928ac0b1e5ffc0af2248c08616d5c0649670bffec689bffbbfacbf675020bf6525e3bf61314cbf20e6ffbee4e47ebea4a8a5be8673e1be7da390bdf2cf81bdeb5711bd5eb478bd509bb4bd01462abccea24dbc777368bc5688b2bc49da59bc2473d3bbf43833bbd58620bbbf7d07bba40361bba2cba6bb8b29adbb622211bb5dd0eabb578296bb50be2cbb1ef53abae3a39abac05562babfbb82ba45c4dcba3a226eb9c18c69b9938c25b978645db942dc35b90bdbccb900c70ab8d34110b8bca065b8bb052cb8ab738cb7e582afb7cf7831b775e789b757a9ecb74fd61db73aacd9b6d65c04b6ca8126b6a6ebc8b6a3e8beb69aadbbb6982fa4b6525b99b601b261b5b9feb7b5443276b520e076b507e5dcb4eee724b45128a4b3e5a797b3e5412bb3d033a9b3ced262b37064f7b36d3838b352730cb33b2b05b2e8fed0b2bd14ebb2b23646b285daacb2763edbb2476739b224a1c6b21b6ddcb1e52117b135cd35b12a34f4b11b8b2ab0fc9c35b0f6937ab0f37fbdb0ef5a65b0ed658eb0b8b8f7b0b8118cb0ae0f9bb07f84efb073c4f6b0491ee8b047e311afe88eb0afe85c53afa0a7f7af3198ceaeffb013aecddec8ae97b43bae64bf52ae47197eadd58668ada778d6ad33e2a1ad24ee1cacdd03ffacd4c989acc877a2acb5a90baca89858ac32a0edabf97be1abd7de19abae4576ab92c5c4ab738a1eab4fb796ab3ee2bfab0c8ed0aacbe53baaa1c261aa6ee7d7aa6e0407aa51edbeaa25292ba9f1e9d3a9a1b469a99c71fda97660b6a96e1994a90d6407a8c2f510a8a3a723a88fa36aa87df4e6a82e78dba8062fc6a804c225a7f92cf2a7cb3fe9a7bb2598a7ae89a6a7ad3cb6a7990352a6e4b915a6be8efca6a1da7ba6385923a633c3d8a624fca9a5db7f63a5a5e512a5425088a4fa75d8a4c1f51aa49d10e8a4746d3ba46cd12ea40824d4a3e556eaa3bf9930a39e79a1a37ecacaa37462daa36d8e80a361e423a3610c28a34f3e3aa34b9232a319b1ada3196fafa2fc33a4a2ca7646a205a800a1853106a0ed2a34a0e3ba9ba049bf2ea034b215a0091599a0000fe39fe4a10c9fc903d99f9b59ed9f5cf2ee9f1eae2d9f14034b9ef3f62c9eee64129edc52049ed662f19eb392029e9f4f859e8aea809e50141e9e00256e9da065f99d75d67d9d65f4059d5093219d302a869d1ff74b9d1eb4cc9d107fd89ceb936b9c65b81d9c549c9d9c4e3fe39c34e5d19c2d6ad29c1f6ff19badc0cf9ba82f759b9c35ba9b7d83419b648ed99b556c039b1808a09ae7625e9ac355539ab3e7b39a59bcdb9a04fa439a03625899e13f0999705a229951aa9b99511295994ecaf89946f17c98fb721c98f8682098df799998dde61198b0d8cc98a5abf7989c67f698813df09854fcd8980f5fc997f3bf969771e51f974f454b974180b7974124969733f8d3972079c7971fa450971bb7959702c67c96c2616496c1b9c0969adc5c967d6ddf9661275895f30c5f95c945379552b2e49537a39c9534b02195129a0294da886494baf54794a13490948ea65d947a6ad394468645942e6cd89409deec931175719228c3c992207a34921e482d920ef44f91e4ad1591d6cb8991ce55fc91b567b291978635918d05cb9172000a9158c8e19133c60b912fa79c91232d029113f79490f677cc90cae9e4906b96a3905b9ac0905538fe9038c017901b545d8f6707828f51ccf78f4a01148f44aab28f372a698f2b83f88ee95b238ecba6308eb0658a8e9ac2a98e949cca8e3209b28e15fab58de2dc558db9267a8d7be7558ce57c0a8cb08ff68caa98a48c9845d58c5eb8918c472d718c3ff6da8c137de18c0bfeaf8bef40908baf08f78b9e10388b5a805b8b2e277f8b1c2c028adc5d038ac007bd8a9bb36e8a57950f8a3208958a2d187d8a1f914a8a16eb7a8a0a521d89eb406e89be89a1899b988d898774628983b6a3891f892788fcc1db88e3924088e18ef888b7f019887406ae885881918828cebc87e504e987a6c0a587991bb987964b89877261148761250187603cf58724e26e86faff5686af30688677a8df8628c73885e63cd285dd32e7859ed649859c8952859469b0856767f68562b017855a96e184dca93084d309238472724584078acf83dfb80f83d874d4836f3a108302230182b9fd6682a1e0a98261380f8216b2d481aea06681a626a4819779db819286f38189942581889c9e81797c2781681ebf8154ff3981436c6980d815d180d0374580aac8a180996ac68090c0d6805508227ffd4e007ffb3bc37f6a48db7f5bd4fd7f54d4427f0087ff7efe92677efbb9ff7efb98207ee99ada7eda047b7ed3af557ea0a3537e58e1ed7e5726c97e3264807e1aa03b7df7811a7dd7fb557dc91cd17d45d81a7d39a99f7cad39397ca277e47c55d51d7bf8cdb37bb58e527b5157827b01a5e57ae7d6d37aa1129a7a6364e97a630edf7a1ae0ae7a0de34379f007bb79ecac1a799f5d7a799bcbbf79828256795f0ed178f9f96b78a83d45788ad4b6783e9ffb77e3a05f77850ee8776d25457764bdb9775f0169773a64a87714f91576dc243e76d294af76bf661f76b699cb76a47721764dccbb764993ec762aa5ea760b7bc775ff14c575ef31ea75e8acb775d69b24759775147550fe3d754c3fa675455cb17501d0e974b0cce57497280774689895744fb6f9743bc2c5741e955f741734d974028df473d9fd0f73cb0ada73749f0a735c3c7272eee19c72ed57407297e55e7281e781726741a572672f9b72548239724dc2a871f979df71f507fd71d36a9371d0c719718fd78871779581715879f1714b7e807143bb14711a23c471005ce0708ea58070253afd6ff7841a6f6788b16f4297d46ed8fc1d6e6ae7b66df6fa216dc33afd6d1a59bc6d09d19f6cd55edc6c342f416c2524c86c1b12546c0345476c02e8606bfc967d6bf480486be3207f6bb9beb06ba05cd46b67d6486b5de67f6b1b7cb96b1658366ad5aea16a7d8bf56a6eba1b6a4cd7626a2e625b6a05279769fce6b069df9b0669781ebc6968148468eb310668e516d768df79b768ccbe7668c14a9b6870340468202bea681eb17c6804e0f067f520b467e4040167c134d7679ec2936777810e6769e3486734bef06732385b6725faac671a2ed566fef68766ea7dc766decbf066d4acd166868e2d6626eb5b6612295966086e3f65bb3f486519c9ae650a265d64fdbc9464ce10cf64a85d7b647fc832647805ce6424b788640f7f4163fe3b9763060d8f62a77d57622902056211cd7b618efa6c618842976186bf5a616a10076162552660dd8d32608ee77f606938f9601fc6205ffc736e5ff183c35fe471055fde68335f90bdc35f86984e5f80f2745f7ef77e5f44e9c85f0bfa3f5ed977b55eb640455eb213955e9d36985e7623545e594a5e5e39d70d5e382bda5dd464775dbe69565d6f62365d4eb8055d1f33695cf55cd15cefd9615c68652f5c632b0a5c1da0965ba99a9c5b903dd95b8e93835b70bf6c5b6a0edd5b5e43725b50614a5b21d2065ae617be5ac7a9a95a765dee5a36e6785a3412a05a317c655a2c7d8859a03972596e4298596b99f258e6d1fe58e4db7d58af755d58863288585e52f5582b61895826b115580d610c57d9f72e57c0b52257a0a6c057787d8e5771b0315738f4a1570c8fe256fd3a2b56e7a74e56c4a5d756c3efb856abf271566eeeed56591295564e574b5638434956272a7d559a750555904f0e552f6f1f54c074ca54be22d25477b521546c6fd65461ebec54570d2b54504fab5446689d54384ec8533e54b2533e1a8d52b6f87d529af9f1525a505c52515f9a523824ed52219c7d51faf81e51dbcff551acc8555198828b518d2537517bc97051495be45143382550fc554950e0af6450a9a7ed50a91e04509b73d050351cd85004da074fc066ed4f85278c4f7c1a7a4f6370f24f482b5d4f1aa6ee4f12304b4ee649b24e891f154e3bd3184e2432d84db425fd4d7df1a24d0be0634cbbffb84c6df6884c5f1ffb4c01d6354bfe69164bbdbf814bb5d8bf4bb2121f4b786bee4b52e6a74b31db4d4aad04954a7ebe274a6087bc4a3b04f049f54a9749e1292f49c8530749a99d44498e28b14972f5344970444849139c2749103cd54909fc9c4900840748f83b5348534c0947b23e3c47ae15cc479524b3478cb1f5477e4368476a103247213b95471332c646e022fa46c7b4cc45e801a3458157cb457722a4454b76ed4504382f44bfa18844855bbb4479fe8c4430108543ecbf0043c24459436a15ca434bdbaa42fb871842f0b96842bb220042a50cf74286068f42770b4c4269708342428abd4201e128419c505941655fb041135ac7410868d840f7560b40eebbb940d0a13240b1cb1b40a3342c409618bc408faf464050bb4b40467f55400eee2a3fff94ae3f47dab03f37685f3f085bcd3ef29fc53eedd9be3ee6cda23ed040393e91319d3e7ed27e3e7bf3753e6945d43e472cfa3e3d21373e1e8f0a3e09907e3de9a2053d8c1af93d48653b3cd255113cacbd3b3c852af93c4a1ec43c306e6f3c2f48703c0ca9813c04b1833bef8e973be00b6c3ba3c73f3b6b995f3b59459e3b37d8973b2e11a53b2d4bc83acae8f43aa949b13a9777dc3a753b373a41688d3a3253f43a12afe839ada02839a59525393fd0fe3934e7693913323a38f8050d38d99a6b38bb2cf3385884e3384352253838b7763830393537f4a0c237d3236237a9c56137747a053768bc8e372b283b3724fd6d36e5eda436c92f8536bb256f369bd306367caaf43649e62436459936362ee789362b390e35c074d335bd087135984dc0353cc50c350a0be934f31df734bd9be034b62bca34b14ebe34850b0e344069d734218f5833b923d333b0a559333a3f5632b638f732aa9b453289fbe53278d6c83224e52a322187d431fed16331ae03e5317a339f31578dcc30ac2acd3097c1593022a6582fee33342fd85c012f92e6362f8df6572f4c613a2f4834542f33018a2f2b24972f17f9902ee985002ee10e892e93319c2e92cb302e8f440d2e38c2692deccf7b2dc58eea2d8bb9862d8b478f2d540e532d4ba2f22d4730db2cf982322cd7109b2cbb4ca72cad0c372c8e4fda2c65fd4a2c2eee2e2bf4d7da2be73ca12baa263a2b8716822b7fcf712b72a3c42b50a7ed2b3497542b2996f22af5c3202af458bc2a32020c2a18cf7429ee7f1c297d9a352915f146291216ae28d9cacf28d5b4ab28c86c1d289972e4288b4d3c286c27ad285502db281cec4627c0230727a27aa0279a91042782538e2764f2e6272fc412270093fe26e02af226dbf2232669304b25fe373425e9d8e325ab9a4d25796f40256bc8aa255fbc0b25107bac24faf6cc24d4066224820ced246c11cc24671a76244f3e6e2441cf512428209d24267cc6242323ec23daa0b323d5f91c23a45412238b52822381ef342365311523513128234b20d9233aa4bd233358fc2312fd2923065d1722c95d1b22846139227ab52d22663e5c2265c8ca22654c77220edb7821f87d05219088c0218b4afe2172dbae216934b420ff0d1820c04d4f207dd6462063a14120609bfa201904d81fd4dc461fcede721f8abbda1f33732e1ef2dc1a1e72aad91e4bc1a81e2626041e1518371e09daa21dfdc9f41dfc8d301dc6f9b41db1c96b1d7e86d81cb782ff1ca938811c59a72d1c5987991c3dc45c1c32bb0b1c3023f61bf9fa3d1bed525c1bbe4bbe1bb39d581b922a4b1b78b9f21b680cd81b55ee031b3b67921b3829fa1b3734931b31a2b11ad1730f1ac2e6471abe58c31ab69f9e1a9f2ea01a630bc51a5e1be61a4ad0751a0a7cf319ea45be19d585da19b9aa8f197d8f3d194c978c19465aca191dfc341906288a18caefbe18c882e018b28a21186dafe818462b01183acdad17efef4b17e3c09417b858e317afb04617862f01177cdbfe1727ca7117022f5116faf47e16ce6f3d16c87b5c163c3d76161a12461619b45715f6b30215ac27e51594ec6315940fb9153cd8f3150f019214eb1be614e3f1a214ba805014b715bf148d614d140ff8e414070a4a13fae4c613b38fe9136933de136870b5132ec7f512e33e6312cd6d6d12bdede9129649cf1247330012351875121489a51202e36911f4b35d11b0508111ac17b2116feb691165f3e1111a8a3b1117a7541105371b1096f820108ed1a51083e1fa1069f595101d7824100e30bb10083fdd0ffb89210fb3da9f0faa0b0f0fa5e3c90fa03c230f9b4c440f8812690f69617a0f51f4c30f026cf40ef6daed0eb465cd0e79e9ed0e45d68d0e37c80f0de68cf20d87bb080d8237980d60714f0d4cd1b20d35ee590cf589410ce8c1890cb2b2f50c7a2feb0c68bc280c32756c0c26bd6a0bebd21b0bea445f0b29bd5b0b2881c40b226e500a76fcab0a73f0680a34ab350a21c08909f90f3309b366aa094778a10913c602090584f008ed7f8d08d782f507c6db3b079eee19077248d307171d200714fa7406ed80df06e94810067a1161064df79006383267062b6db00622ad45060c671b06059aab05e510d505b6f616058c804b051f38730512bcf3050e019504e96b6204dd9c1904daa282044db4cc044844670406ac1a04030bcf04021f06036a70cd03673b1d035eabb2035b20b5030f3fb0030de864030a114e0305507e02e1d1a202d658c102ba382402731eb7024d018d01e59f6d01e53b8201dbba1b0195ad8701890faa015b19310112323e01073cd000f60b6b00db591100d6513d00654dd100095e14
  | 7 => 0xffb584daffa20adfff7526feff5387b9fefbfe6dfeee60d2fee55093fe77bce1fe0e5d54fddd2cc6fdd38819fdb5d1d2fd86545cfd432831fd24e625fca01e31fc9a7f6efc32b6c7fbdcd5e8fba042b6fb78ec70fb2551f2fb0c2eadfaf34611faf32447fa6e7e1df9e5b6bbf9da640ff9bd052df960eec7f913317ef904eaecf8e4027ff89404edf8464005f825bc09f7f7edaaf7d02e93f7729c93f76f95b6f66430d5f65b56aaf60f7c44f5f41bf5f4f49af8f4ee45d2f4e68c9ff46134eff411babcf3e7eaf7f3ca6a26f3680e3df33a4f0af2f5b144f2e34649f2e205e6f2e05ccdf2d8e475f2d5f81bf2cf85ecf1c1b90ff18546e0f12f6601f0f2d2cff0c289bbf030766feffa0040efabae7beeca94b7eeba5ad9ee68e421ee65c197ee5c05dbee4f37beee414ca2ee0c05aeededd691eda798feed873dbaed42256ceced2b2cec7bbbe6ec19ab42ec0388a5ebf6f3f2ebd8ec20ebc37e1aeba7919deb314c53eb313a36eae10e42eaddc273ea792e56ea5c464eea513b5cea3700d4ea31cb56e9eb29fae9b1bad9e90cdb92e880059be81614d3e7c7f2efe77c91cae76b1b03e70df402e6fc17fde6c2773ee6965631e68c9454e66c965fe630032de60b8a45e5e1e426e586c251e57a939ae536e700e4fa8acfe4daf6f5e4b804abe45e7057e3a2f1f5e39c0ea1e37780b5e34fb89fe2d2f70de23fbb45e13abe43e12b7c39e1252713e10c6029e092d30ce0177d2ddfd69ef7de395972de3947f9ddf515a5dd5ee158dd5bbf5cdd4f556ddcfd6350dcc04759dc89d666db79a078db5ce259dae838e4dac82224dac31444daaf4f42da468d37da3e4c50da1fb1eed9f34d7cd9b9845cd9426469d85c49fad8508c83d77ceba3d73cd9e3d6928437d67a8fdbd677b72cd668ac97d5c3ea28d53f2234d53221ced4ccaa12d4c4692bd43fa137d427727ed4220f4bd3eefaf4d3e0140ed3d8ffd3d3a20970d319a16dd253577ad2383713d2168984d1c05cabd1551513d100ae3bd0d04d1fd0cee55ed0c4c00cd0c2a102d0517cf5d03dd90ed024aed6cfc53f0fcf2639f4ce560db6ce4600e1ce358fcacdb0c7d6cda9888ccda31c9ccd93140bcd8a06adccb5b719ccadc1c8cc5a3c42cc55eaf7cc150a9acc000a18cbc376e6cbb4e78acb85f5ddcb46374bcb394c3ccb1b0975cad949ebcaa846bfca924b9eca6447ccca07e945c98be33cc958eb2fc93665aec9244dddc7b31908c762a500c75dcea2c738ffffc6ec5842c6458578c6243b94c60ea924c5f8ae03c5c91215c55acf4dc4f95a57c44c5fd6c442df8fc434697ec41e6eaec3a8ac6dc2fd945fc2e04cfac2471ebcc20f8978c1cca89cc1b176a1c1a453a9c18ac184c17d6de3c1038b53c0fb4a6cc0768278c03e0b00c025dc35c00fe114bffbbfacbfb2c23bbf6525e3bf1a96afbf12d1d0be6c64d3be069033bdd73198bd105f5cbcb11a56bc8f4cdfbc777368bc520caebc46df2dbbfc2050bb622211bafd0f77ba9f95f7ba784783b9fdae2ab9d2c738b9c9f54cb90b4fe5b8fc72a8b8163f30b7b70b05b71c1215b701e23bb6c54cefb66f6e2ab6561b6cb647855fb5fde55bb5cc1d9bb5c2bd6bb5786c4eb57757e9b562712db551fedcb4fe645eb4e7384bb4452c49b4210f43b402e201b3e9fa49b3e5a797b34c292cb33f4844b313e6c3b2ea9d1eb2e2addbb22cc5bab21b6ddcb18f1046b18d0c75b1608224b1485b43b1392f67b1328000b1133384b0fc9c35b0d2e4dbb0543102af1c8565aed45cdaae6f8afdae47197eae437d73adca2733ada778d6ad927de5ad72eacfad3ab8a9acee22dbac32a0edac0b4aa7abf21168abba0846ab934bcaab85827eab49b311aaf930edaad80e16aacbe53baab59cacaa9fa18baa414b2faa2f4896aa1a3980aa064b43a9a1b469a99e5a0ea96d4fe9a959adafa93c8a62a903ad92a873c0b3a836d4f9a7991107a7990352a771ad0ca73bd131a6be1094a6069f8ea5c56c0ea5a5e512a5637b66a4ea0a40a49d10e8a4623102a459b5c3a4462c61a401580aa3e556eaa3196fafa313aec5a2a8e657a27c6061a270df9fa24984aba23b74b0a1a9009fa19a65eea188e01da1853106a1442d6fa135459fa0c9c82da09c432aa07b761ba03bae01a00915999fb904cb9f6519699f01f5349eb409619e837e179e79bac09e3782c39e2b11d69d989dc59d0c04f19d016c419ceb936b9c7424829c2e92989bea3cb19b9111da9b24eedf9ae7625e994ecaf898f4e7c898dde61198954baa98813df09801064097fd793a976d229b9702c67c96db703696c26164968180929625e99f95d9738895a121ab956d552c95483a8195323f6094f0ce8e94c3728d94ad776c94a773e494881880941ec62093cc5fe893688aa69363db9f927c01c69228c3c991e4ad1591c2b4dc9158c8e19126bf8390d3b791905730f390491065903315448fc49df08f74d8ce8f348b2c8eec53988ee5863b8ee4ee358e678ba48e3cdf678dd1472f8dace6028da530fc8d7b0eb08d3e2dec8d3842f88c3ff6da8c344ad48c18a0948c11497f8b9e10388aeaeaa28acbe9e98aa7f7ca8a9bb36e8a85abb38a6e64048a2bb2898a2a8f618a16eb7a8a0e467389ed297c894b46c98914997c890c58958900fb4188b70e2f888790a1882f20228828cebc87b223cd8628c73885f7c77185ec0e1885ce711c859c89528573f249850a9ffb84dd9d928494e8cd840d2e79834c384a8316bef182cd9ec98207f13681f8d9f781f29431819da73a819286f38154ff3980d03745808e86e5806c115d803d7abb80333d49800341297fe749697fc0f41d7f5bd4fd7f1262097f0087ff7efb98207ee86bed7eb364c77e5726c97dd617427d2a27297c9dcccf7c55d51d7c404a9f7c2031287bd1a37e7b6ce7417b42157b7af92f897a74f5fb7a4ece527a48e7927a1e41737975b7327884452e787b4387787a63197835bc49780acf2777ec5a2c77b044047710a1e876fcdaa476dd962d76d294af76ab3e69765fe4d2764dccbb764993ec76267675758235b4757aab19756c3a937555d1427507fc1d74fe247b74cbf60f746601637406aff6736364a172d9b3ba72d97cf372c6bdef72b5553b7297a1487294dd6a726a2fef7245a20371d36a9371ac144d714969f2709e5f5b708ecd97707fe902704880967041305f6faebc4e6f5bd1416f264ecb6ed53af16e698fcf6e3fdf586df6b8806dd27b9b6d253b986c2524c86ba05cd46ad938516ad5aea16a9301a06a2d436e6a2b03a76a0cf6b169ecacd269cff23469b8917c6996437269781ebc694653c868eb310668571269683b855767f4c0136758398b6725faac6701cc6166ea7dc766be78f266af2490664d822d65f66ec66560a5856519c9ae64bcebfd64b120826424b78863e7254563a2c33663342f03632abbfa62ae355c62a5ade3629d6cfc6294432962682ec66255fd256218a508618efa6c617018856162552660e68f3960dd8d3260a60c9060233661601589d5600d48ee5ffc736e5ff183c35fb5e6f05fb3ebd45f90c2505f8880fa5f0bfa5c5ef5c1da5ed977b55eb174d05e1b60275dcef63c5da9a2825d9e42e05d4eb8055d4995ae5cf55cd15cefafa85cb661a65c8a9ba05c7f61d75c632b0a5c4cf19e5c49f20b5c2297175bc2505b5b96f9f65b6a6c4d5b34a5c55b0e1ed25ae1742a5ac507325aa79d695aa2da995a9198345a14c06d599217375939b55e5927720458e4db7d58025924577660b45771b031576dd15e57232731570c8fe256e5399c56d0ceb2566eb8ab566424af5637d4d55622c31f55cce24055904f0e55719ffe554f556d5545ecb25533a0ab55259f7554f25ce254e293b354a0d781543f5f255386d72153033dd652ec8ffc52e6d2e052dbe2e252cdfa345235292351d1f1f051495be450e801c3504b6302502675594f9c1c934e8f71d74e76e5bc4e69a03b4e4245474e2afbfc4d4ede4b4d420e204ceba74d4c5f1ffb4bb6b4c84bb1c5674b786bee4a7ebe274a30435f49de3a9c49bb84ea49ba662549a99be549915e61498e28b149890f0049885faf498745ff490397bb48feaa3648be00a14880d34c4859785848534c0948275334476fab95476bddf3470f224e46e9454f46dd3784465b6c89463a91dc45c8f87844eda8644489359343e758df43a89172436a15ca42e872f242e0e9a542d7682f41fd133e41fa305e41e68a04419c50594134e28c41148d3940f9228440f3e52640e98f2a40a3342c404744213fcabd833fa8b0273f774c6c3f04db753df459753dede76b3de613733dd363653dac08713d8c1af93d7970b53d3f2a9d3d153acc3cf4a8c13c94b9193c8b866e3c80d95f3c4ff18f3bcba69d3b98e5113b77c23a3b1b88913b15336b3addaed13ad7d4a83aa0a4aa3a4b644139f961d33909839138fb218b388c77333884bb9d387a469937704c71375f560d366724a0362b390e3607070f36065080355f9aa834f4e1e23474066034576b8e340a5975336b3236331093c332e938cf32b378383284f268324098db320eceb531f01ca231c83aed31a1c02331363b9f311cf82f3058b8ef305796e6301e3a202fa8a0862f867ed82f5f9cc22f45c2fe2f4440c52f3533fa2f01c40b2e94e3102e934b7f2e3851e92deb54cd2dc4c4632d4ba2f22d302b062cd704532cb2c6262ca296072c8d0d322c6b051e2c2eee2e2bb9b4b92baa263a2b8682fb2b227c5e2b09bf402b01bb072aac25632a7269e22a4771fb29c25ae229949bec2987ceba28c81a80286c27ad2861fdbb281cec46280287de27ac075f272fc412268758df264ef2e0260a600f25dfe1632585981b2570ca392527cca424fd5cf924c3587424b24abd249fa1e2242e7ce524217759236c11f121fb9c3821e6e60421dbc829210b35f320f6e51720b2ce63206d23c120411a852026ea2f1f84a2591f3b92aa1f08a8d41ed274561ebca59b1e7846811e45aff61db36be81da331981d7bd6a41d5517f71d422a8e1d3562ce1d2f51ba1d1e69a41d0cce511cf70eb01c2fc13a1bed525c1bb01d6b1ba77cea1b6b96881b5491dd1b3829fa1af397ab1aeb56c41aadfa971a9f2ea01a9558df1a6c31861a668ed01a15e88d19ffed6c19af7f391984b48a1969d4bc19437ec418e9a76718e50cc818cb705918caefbe18a4077c1894a161187cac88186dafe8184627ca17efef4b179720da1788195d17595d9f17342744170b06141704d3c816d1f8ed16ca41f9165e5c7215ec2ca815beaffb15940fb914c74ece146aaaa0144c75b5142739c113d5273a13cbc5a213ba01a413a271cd1398400f136b29a3136870b51361a3eb12d0874f12c510c312b897131292485511dbbb561165f3e110e92bfe1096f820102320870ffbd58b0faa0b0f0f9e58930f7fd8c80f69617a0f5318eb0f280fa50ecc50250ea989900ea6f5f80e6dcb820e6154730e3c37800e29f64b0dda06a10dcea94d0d84bc3b0d60714f0d3a3ad20d2548170cdc50420cb2b2f50cabedb80bd3f4420bc54a810bc07e2e0b8982ec0b23f66b0b1140140b04baf80a24756e0a17402e09ad7fb10992783a098ddba508d5706d0808beeb07c7e1dc06b5215606a0292a068a58d0067cfe9f065f407706445b42063bbc170622ad4505cc337a05a0b5fd058ad7d30540986c0539bf69051bee09051816120517b53a0501c77a04c607b104bbd07804b5592b0431578703959c0d037967de0316633a02f4c95f02b2dc57025fadd2021b83bb01e91e1601890faa0183628100ce23f200b649f000a18be1004e707200416e50
  | 8 => 0xfba042b6fb78ec70f0f2d2cfe76b1b03e630032de4daf6f5e45e7057d9f34d7cd0c2a102d03dd90ece560db6cbc376e6c2471ebcbdd73198b66f6e2ab0fc9c35b0543102aad80e16a270df9fa24984ab9fb904cb9d989dc598f4e7c8905730f38ee4ee358a0e467381f294317eb364c77835bc4972d9b3ba714969f26faebc4e6ad938515f90c2505f0bfa5c5a919834599217375622c31f55904f0e53033dd646dd378445c8f8783b15336b324098db1af397ab1a15e88d19ffed6c13ba01a40f69617a0dda06a10622ad450539bf6901890faa
  | 9 => 0x55904f0e
  | _ => 0
def PT_U : ℕ → ℕ
  | 3 => 0x4623003820200042230004220003820300302310042220003c340
  | 4 => 0x1963001183200114320013c350012221300d961301f02140150334019121300f8330000121401dd2130091343006c204004933000fa330008d20500ec312011761401dd214009e3200122214009532000d9a4100f1614001962001ad202018a62401db100012a21401db10301db102001521400bc614008735001982140193330007934001e220400c321401a82130057224008a241004f33001a8214006622300cb2140034330012a21300e0203003aa41018a2240138100017d10001a8212016c343013810300c422300572230138102006622400e020401b1b12019d330013121400c4224011f22500a920201aea41018a33001733400131212014d3400139a30
  | 5 => 0x6192210515b4002b53300469624041db2002ce321026a10403c720302a3103003a21502641040619204028e30100a16200583303029010301cd10201e5313028e320062c203001630403b2320001721502f920605972140548615008021003a2330014220304b0a52003b203026a10304703400397330026410304de2140513615043e20200f733000a82040415a310508615025020305d420202a310002d020305e721400a8205036e3030101203056930203b2b20054c20501cf10001dc1040315203060220401f120403c660201cf10401cd10403c6e430187201020d212052f215052b21502a3a3006143210314330041d100043820303f02150526221050b2150264a41050321501dc10300d8330061920501cf10301cd1030609330008520301f0203058b100055f3300373e430375a3205a3221060d302020d215062c21404232140443203035573000c4a51019e33000aba51053521405972100310710055eb30015c20304f53400548215005033000a510200922120545215059630401c5204037da1003a12210227614052a2150355330011610401bf21300297120310100047d2100574312017d340046f21501cf720048c204006310205b0204013f330019a2150135330023d202046b21301ab21505d4201028f30104de215009c202049c22103ca625054c20301b134003c720405923400355b300029102015c22500a5104062c21501c520301a930100f4330027d10002a3e430505210057730305532140415b2102f1212023b34002f2a4203f021400e8310041da4003b7b0201f910005df3040473221034f330014520505a320400e53540423215006710400631040484215009121000a510305c3330026ae4300742050264a3105d133002f231301cf32002641000533303016133005d530100a6321048e20303c7221057a30401f9f0405b0205041221000291040067103031522105c9a51041db30006310301e032000a5e320067a02043d20300722210574313030d301020db0305a3203005a3210375b1201cfb200412215044e3040446202058ba41002910300263300415a01007c2150553215007921503af221020621003cd3010574a5101cd10000a5100005621502f2a5103c6100013a33005a3205003f313052c3300496303063f32005e8104055e10303af3200339201000335406317200227a5105f62030534a51064a20302be3010112340020aa5100ff33005d2340002733002a3a40026730401faa5104b8310033b22101ae221007c212058b10405d33200492203055eb2005ca33005f4321033830103cf3030407204031f31001ae303055e10102f2a4105fb21500a8203058b103001930300a5a3005b430302c632105e7215061332100ce21300cc3500315205062c210055e1040264b21009a22102f1214040b30201c5221060f6340235215037da2003f1100053632000297100553332054c22101bd61500a5e43052620403183300542203063d20200a5a400143312050f3200303340053032102a821503c530202ff203047b21003c530103623030348210006360200762120072204041d103001030304151020535215019b3020095340052620505916140522236000b303037310001cc21300c4a5203f1102024f215014320205b9202002910004f321501a3201029010002f833003c610203f1602025a202058c2020375b02001321400e521301452040072203041d1040583b03038d2100415104060f604030c2030582330042d205037d10200802140526203046b35405f2210037510102a9303026e30101dc71004c520303f110400cc34004aa3140405204041d101020c210047d2150570a4201c5205041510303e221002f23230540330028830305dc30103c610403b7b0304fd33002fd330023e20402f233003b2104042333205c53300315204019221503f110303bc3400310102014e301017031002f2a52058be4301e7304037d10403c610303f535403f033203751040373104041020403b21030624330010f2010310712037a203026031405f0210008221505972150415a41063c20304dc303039021203c433000762150407205037d103007220502b03200375103037310300cb202026a10002a310105b4a52058ba3103c7205024c33004cd3400264b0100c73400336203031010403bd2150080215029010201622150596a5205032100591a5104b83200574a41023e20505e872000de31401ed2040603615033433000362130020215026a101026410203b2720001321503453210528340018934003101030515340064c215054c204029c33004072210092215029120203751000375a4203723040355100062121502a310402e732000631000285301051d21300193060001210029010400a11000148303015c625059363500a8221055e100
  | 6 => 0x32aa2002f4204034d20401ac105008562601e622100a920603b133002b6100029e1030015205028a23100d330403eca01004562001fb206025520601a01050109a01019e10501e13410229330022a10002f6230019c1050282221014010402cbb40006821001ce330016210101c71040197104035520500ba203013f10301c972001d8343018f105026e203023fa31013810101be10403c8b310048100023aa31032d212026d3140170a12012f104035110001891050240204018710501c76010182105027af3000c2a0101ba20300af33001b51040109b2101f0b2002e3100015f34003ec70201cb34300e3303013f62300386020034303034d203022ea3101af105022aa31012420301ee330033e215037ca50016db05024f303012f634004e330035630401c5331012110303ae22103bb23000d733000ae20202853050284303010e21202b6b30016a105030510001a0104029f1000197e3102362230048630020d6040114103016b221016210501971030276a130196105013c204021222103d9232022eb0103586260210b3003df205016520401fe340013810202d8203018f1040197e2103d522102a76040191330039722101ad3430309221013420301b1221010910302a7e520187104017d204024310003ae2040307232027ae02010e2040233221024c22101ad203015010504062210114623013c20302dd230038033000c27010197400002c3030018220033b21401943410170105040b23000c534002653300197e300202204016a10401f5330023ab3001bea4103df206035e230014010103b520301e0204011c2210162104027a40202e2a61017f331013f1050197f40023a10103ae203028e312029920300d2204022d24100ee7040138105030d340015b23001bea5201763430197e32039f340021930401743430028203023aa40011731202d131403f971002153040173332027a6020322616033623001b5721015010401f0712016a6100254223027ae4302ce602013b305022a1010278e54015f350034a302009723003a221502f120402053040360b1202ee2050170a1501211050150a300079303027b720029120603ffa3003b520601db70200d6240011a10500c4103015333103c862001cb62500c2103038b204014010502c033001141050195206034d2060351b31013fa300197a410196723013f10400ee10002d4610026f203023222100c460202d8205013810401d133001d822103a320600b6102012f1050109105039110000c63300197f4200b4103008334001de24002f122101e730500a6a6102ee22100b110301322030019304021f33003bf20301dc20302633400015203022522100c82210150e430355206030e10001ad24002a32210276a12023f60300b6632040cb40038b20301c5220013622100b461301211040351a30013422102d8221038b20603d1603023fe54027af430053330012320401303310276f04023ae5401f010201ef10303c034001beb4102f160600ee1050353e53011410401bc100025c37002cd23200fa2040162702023aa50006c303007822101c7b20016260101cd360005fb21018d205012422103e27040231203007ea51010910402a521501233430046312017010003af204021360300b822101db10201053400150a5200871040121b010082102016210002882050121100013f7200231204034b2210276a140235220004bb3201053300132206003530300bc304006d10402fb330021110002c1221006b10400f3330023b33001c76030087624034f203004034000c41050301b0303011000189a1300c21050210e54033e21301a52030262a62020de2502f8205005f103035310001003310364221018d2040008735033b215019b3040006703030e630005410400b610500c7330025230400b410501afa12024f304034b32003dc23200b1105027a4040130321021073002af2210074221020f205036c20402f8213014f23003851000352221004b10400312400150a31034f22101f360301af103024ba13027ae30004510300d030600fc2040054624028e616004d7300121a51023830400d82030209b01033e216020120500e6321018e20400c4104023922103d833000c210401c3212023fb3100c4a120320240005f10100fb20401fc21500456230196103036010000c2a020392702013c22100be340029d20501a0720015b221013930301d82040060221030322100b61040160314006a23000b4104026f221022ca62022430500b110401e620502e52050087105027610000b1a020054100004b10203713300082105023fb410273616007e10500ea2060197f21024020500c033103d1a0300ba22102d2203022f203006d10501cba6102ad100023fb51006b10503c620302a822603ecb21032a71000d0307000f204029f7020120204015722101d0215032e22101bea4202cb1000162102005f1050145336037b20500fa60602a034003be204006d100020c204029120503d0320020f2040231205003870301be10003273030208a610185212027a4030387304015732003ff103025020400ec33002ba2300197402037f34001c02150150101016d30503f9103004b10500821040201204033134000b66300381304007e10400bb2160045105013872002b43310000203011b221007b3300034b0401d9203038924003ec10301beb31007f213003810503c8b01006b10102f1206024022103df2030197e4302ee206031a34000827030197a31006d60403f9613014010301e9b03020f20302a7e54005f104019710003ba2040017330018910001381030158304033fb20022162603722030054105019322101d130400dd34002d8206027af40023830301473040057340027a4000140b3000db34002be22100292400073331004d105001c1050221616005fa30009920601d02140045104008621401cba62016db0403d835003c8103013f320017622101dbb0103c4103022eb2101211020230b0400c734001bea51005d3310038104003e22103e210002ff6060055332025b100032aa3000f620302e8221000610502b922602d92210089202036d10002cea0101e620402b5221016621000de330018e2050254221040933001c021401fa22103c8623024b33003f622103803400360730027ae420278e520150e540197f430045321015c2210150a420109102012230402f3330027a50003ff10503216030250221040c6300213b0101762060150100023c216024b213032830303c471302a521603c122102ce20203f9105001c104027a50203be22103ffb02038234003d11000398103023120602e520603b334003c32040016330035733001c762002c32030197f3103ec10503921030391103031a330000610403a9221000933102ff6130250203018f602024e2230391602026f20400c123001c021300e1221021bb010398623030423001af100039733003c32030100330012fe25040c105006bb300255205020d10002402060319626019520402f42050221226015e2030385103027a10003b222102ba22100f531303af22103ff1040360b32008a330036033001ac100030130301362040150612009720403f91040134205020f206037c10100cb10001fa230037a103023fe530121a41002a206020222100457210028206038562303c810500ae2030351b210321100028820403c4105039b221040b33103ec1040197404013b360018520403d1203026f20603bf22102e23120250205015da620330203012420503c472002012060114620015aa62036d103019610003e2105029120400451000094330001520601fc216033fb210109e54019c720036733003ff100004d100027af020360101029e10000de221004e34000ce303010960301522210150b3102d334001fb231022aa0203ffe4301f7221039d10501e6206015332101a4613020d60303531030177221016a62003511030196a12039810500cbf05036d603023f100018822103c810402992200305a120353602039210503c41040045a31020de240391105027af3202cea02030f30200583300360b3003c43200301703000a30503d82210150b4101e420302e632300b3330033f10301d021603b83400170615013620301362050203221018c23001342040150b51037733001f0a300310b02040b32103851050071b0301232030174626018961501fb204017822100722210197e20015e2210165205039f30502e6330016f22101c021603f9712037c105032a10300821030126221003b203037a10500c460300b471302a4602012420403981040107224012f100002a2030197403025c35002dc70301beb3200d3330011b223039210403eca510391104023b231006d103011f221021c710006b10302e3b30005a231014c240014010001a920301253300120205022433000b4603036d105033f1010050241020732102f4206022520303d620303462210102314005f10202fe30100b4e5403b520403c4b2003601050385104010c221031b304027b73001bea31030510403ffa3201f3100035310501fe305004b1030087720037c10400352410189a1403f03410351105037a10403a32040197b2103ae2060045101039f306037aa12017620502ad70303c8a5103c872002e5204035172000a4340001730403d16050059303018710001d623203056240035340029f30202e122100f122103e822103a2216038d230040c100003220402c9203036d104033f105030a221025520403f9702005e212035d204005733002766150088207017021501e620302d22210311330036833001df226004ba12036010402e310400fc205012a2040197f0102a0330007ee54025d70400d722102d410301f7230032a1050210330035310403511040197e42009022303592230351320003b221008920302e361401ac73002673300321105030c34002e264500db330001c71001e93030366343019820202a4b1202ff212011020500ad223027a5040076221019750200fc22102b4a6102d4613034a2030150b32033f104035b313009435001ef604037c1000103616006e2030310105015f36000ba2050357331030e10503ffb31035233202b610402ee20302e133000fb205004de2502693030266303034d22103ff10202ba204029d20603ee231040530300bf3300305105016d304001b303023fa510045e5403eca0203f910203ffa41037b2060301105032a104013620601fb20502adb2002c821202a7104013420602b6614016200002a410300e02210321104029f1030256303018d20603ee33003ec10202781000323230033334302a710001d53400276a150132221004b10001e7330007ea410098a610150e53012420603303430391a0200ba2040351b20032e32301613400042340006323002f820603101040314330033e214037ca40018921503ec603020530301422130360a5203ca23103927120121b3103ed30400f8330006b10002dc10501b9304033622101cd35002d41050301104033b216013220502c0340031b3210351a5100ea20303ba22102a4102017322100a92050050a61001a221027a10203c410202ce105033fa3002af2300278102011022101d820500bb214020c203023fa410058304025f240018f20202c610503912020262a61015e20500d123002ca22103a623101fd2060138b300197f3200e024003ffe5402b6105008621502e310500fb22102d630203ffa51007e4050173230003861002ad10502fa33102dc10402f821201bc630011020403192260317216013220402d410402a63300197f2002a71050093221037b2210107204009422102d4a0203eca4103c0360017620401a9221027b10002a4105029f105027a5030392102003f232018334002ce104022e72000ea2210355204029e1050034b03009920401a63300109e5303c47120189a12012632002a4a3002c610403c872301652060140b400243102005472002cb6300202230013f100013a21602a7603028d105009c22100c5330023f103013970601f6330023a10302f1205012f6300007213015a30402ee204004db0401eb3030094340017f230009f20301dd22103652030110206012c23201ff22102ad104034734000ea204030eb4003057230371221037022100fb203001122100ba206037c103022e10300d222103c8a41027b10502a7102022a10300fc2030276b02019520502d820402a41040189a1503c810003b263501f0713027a104029f104027810500fb206029e10401a330303622210120206000022100d2205027ae400270105022e623036d102009324000713030407212019750001883300330204021310304092320211103021010103601030087b03018fa0202e024002e3713020d104004962602e3610000920302cc22600ea205013fb200397340029d204025e105039160300fc20600bb213013b340014b330025b10501d2340029fb0200d03500299321039862001072030351102027b1040391e54020433001d820601ef7030293343003e230021063103e6a6200b0203027a1030278104025c3060392603002a205037d100037a603028934302da24002f334000282040045b2102dd221024710501acb04016c34001f3103033f102024310501f010301ef10401b5720023f10501062030215303023a10501302300197e410315203038733002b67130197504038823102fb34002b6610018e206038d2210121a3002101000015204027ae0103aa20400bb2150034b02037ce5401beb0200bf22102f620403722210333a5100ae20403e93300099203027734102e261501db103023073003f6330025b10400b1a01022e10502c4304029e620022a105025d10001fd2040103626005fb20005334003a52030082100014830301beb5101afb32006ba50029e7230150a5101c3204036320603df20403aa23000ac221027ae3200b4100021c10502f1203018333002e42030243104021b10501a834001a460601e322102f820401a73400360a42013e30401c710300b6100023f10402be23001e5221007ee51026f20503973500213105023a1040353603021110502101050197f3001be10300c02200197b01020d10201bc104009f221027621501cb64501613050353e540099205031073002392030197f410197e010351a4103051030209105021e204040720401b510303df22103c4100002420301c7623022e104022a10401a3a6103d9221024432301af10403d6221033fa1002aa330010970201aa34001bc6340170a1403b52050240343023b33202786030103615002a22100a920401d3221002822101b562302122040231221011122101e9b0401f3105027af4201f4330021c10401f010502b2213021b104034d20503c6221006bb40036320401d92210197102019610400d220603a3205022e32103d5204021310400c471202502060150a410211104021010401f07200162b2102e31030341213020d1050015221023ae43007e1000352330008621602cf231021ba020006100023010001db1050209104020b3300374a62005134000af340022b2300321e540372204019662401af10200cd3020150b02037b204021a321038b205027724003c035002cf33003a322103ae20501cd34003d8340015da61017d203016a10301f310401ef100000f23001f010401ef105010d31301a421201c71050054b03016210301f0320020733101975030367232006d7030288206035ca6102b610302c6720020122101be10501bc105035a330019933003ecb3101fd2050301e540138b32038b221002a204000a340021a3040170a13016a62303632050028205028022101db10401b5105034ea610197e40015010301f73310162603022e721019b330010d33001f63310333a52023a100008710002a4101
  | 7 => 0x2a204000bb310021604000ba50000d621002fb500000f030026e65002460300254030011b500025400000ba010004620001a732002be2100186040034e53000bb01000e101000e504002010300161000013106000db500012106002c405002fa500026730002b40500345030025e54002b100001760300127300029e210030f50001c604002ce40000c104000bb60000b104002a203001110600101060004f430029405001e1040015e6500246210016603002cf31002a1000030e40002bf320000f500023e650007610000c624001f303000b624000f1020007710000e105002a60600131050023a21001210500123300013a600029f32000d10600272210021b600028100002cf410031a600002f10002bf420023621003440200167140004f23000fb30001661300344000025e13000db510011105001aa60002cf510002e500022e65002bf520025f5400166050010105000960300011000029f42002be2000336100018a210011b51000ee410000f41001ca04000f1060007a30002da600033710000e104002c4040029f52002b404001b1040021203001c100000ee310031b30000e400000d105003471000103320009a60000db21000c1060025f02000b1060034f4300294040031b500012b300002e03000962100063030010e54001a102002be3000096040002e02001e6030007a50002a206002bb31002cf500025610002c400001e1000012a6100127230025405000ee43002b4000025f400011a400034f13000c105001ff05001a330001f704000a106000b10500117130011612000ba600010a610010732002bf21001f70600091000004505002ba300004e210021b41001db500009a500010a300001a61001ba21002ce53000b603002be530010b600029400000e7020010100000e601002c5000029f210018a50000ef530021b51002c503002b503001161000091060004e51001510000161040011b40000bb200029e5300216200011710000e100000a10200081050003605001ca030021b61000f100000250500061040032f200033b40000db600004e3000295030010a420010b610033b200004f200012b5000086350025404002c10000005050006624002f1000016a03000a60300051050033b300023a600000703000f7040000e400009105000ee50000c72000166040032e30001ca21002b402001ca05000ba61000b723000b6210018e6500345050034e1200041030005635000a20400036040004e4100031050017100000ef0100294020027a600015405001b221001f100002cf03002950100046230021b210026b600012103001d70300036350034e520027603001e704002db600015e2600051000026e620010b40000ee320008102002cf4300111030001105002bf43003240000286050006106000450400101020032f5000246060029e200016704000bb6100242030010a50002410000017040032e500021a010032f40000d2210025e53001ab400002f030029f430021b010001635000b703000e102001b604000ef50000510200276040025503000d3200018630001c621001c2040029f5000137240026b500012724003410300025040028604000d72000081060002f400034e420033a30000ef310004105003050500061050034f03000a62100036210023a3000162030029f2000136040033a200003102002870400117140030f400013e6500346130000504001b6030012a510003606002a62100013300034e40000aa040029b200011a2000051060007b200030e30001322100232210017b600006b03001ba60000e403000e502000ff05000f7050010e65003450400021050010a51000b1030010b50000110600246050010a600004104000e40100166210012b400010a410023b500003106002eb32000fe26000ee540015604002870500001050034f50001d100000bb50002db30000ba2000182210004321000ee400026330002fb40001c2210025e5000311050018a600034105003310600021040025f4300087340001102002be51002f102002c5050013621002e104002b505001262300106210033a6000286030004e430029e50003163500057040000104001c203001fe0500092210029e51002f632000ee03002950500116130016705002bf50001f705002ce51000ce65000ef54002be520024a21000be650025f13002da61000ba510029e40001ab600034104001862100304000004e200018230000ba410025e020004f500004721000da51002e102002aa050004500002bb21000ef410029e5200267400003a210003734002ce02002cf02002bf510004f53001c2050012100000410000176050000e4100217030029b21000da500007b40002a603002fa600029f510026a6100156030031106002aa210032e20000ee21001f7030030105002c103002b1030024604002ce41002f10600176040034e43002be42002e10600212200000f40002c6020004a31000db61000e40500053300021b500027a21000da2000291030013a500028b430007a200029e420034e500029f100025f030000f510009e650002f50001c6050018b60002aa04000fb60000ef3200311020032e400027b310034e02000b604001ea610034712002c5040008104000b2210003203002b5040025505002f1050021a21002d106000f626002e1050026a510034f530029f40001a100000ef4200281050008b400028b60000aa210026b400034f100010b3200291010029504000ef400004f30001670300236300004e310015e25000ef520006a400021a61002aa03002710400286150026a600012a300004e40002c105002b105000e4040004101002d1020024b430012b41002fb60002ce500027624002a1020025e10002b72000031040001304002810300061000017a600033b60002910500261020034702001ab5000277040006b500000f02001ab30002422100247030010b41000a205000bb21001aa500025f10002f6300012a400031a6100317340001b6000266320033a50002be4100251030000e50002c1040024105002b1040021a510013e64002fa61002f734002b320000322100247040031b40000ef02002be31000ee01002a10600027100018b500024705000d70300281020029e41000a221001810000256130025e400031b60001c6060034e3200291040024615000440300045010005e26002610000231020005b600029e310025e03002bf200030f300004f40000e5000004e50000ef210027106001b605002a2210030f100011a100004e54002be400034f02003410200255040023632000a60600241030016b60000ee530011b10000e000000a60500017300026a500015f65002ce4300131000030f20002be43002aa060015606000e503001d70400281060021104001eb43001e7030026106002bb20000bb4100201040029e430005b500029e300027105002262000216240002e54001ea600001e62001ba03002510500241020020624002ba5100102210004e23002a6040025f500001a60000aa050000e540029a300008b30002cf53001e105002bf53001ca060004f540034403003450200053040000500000ce6400106300026105001db60000e402000be640023106000e501001e6150029f530010b510034e540010230001bb600029f30003110400081000034f40002bf4000251040034e1000137040016a600024106000da210025a02002f104002e1030032f100002f54001e103001eb600011a30002870300221060021106000b32000287140016b61000db2000286130021a600015a21000573000004000010a210030e2000231050020106000ef430000f54001fb03001b105000da600030e100027723001f102000440500276210011a6100271000011b600034e13000a203001b6350002e400025e430034f540001b30001e10600117120011b30002210500211050013a21001a104000ef030004f310021a030003100002ce310017a21002be320020105002fb30000bb51001b1000001b5000216030002405000d604002cf400007b30001fe060003a030033a61001a634000b720000a2060002e100015e050004f410029e32002fa51000d6030021321001d106002b10200247140016b43002310000246130000405001e604001c1020025f53001e1020004f510018102002634000067030004b21000ba310026b3000291020011b610007a4000237340016a21002bf31001b1060030e500023b6000344050004404002ce03001863200236040017105002de62002d10000161050029f31001d105001c6030032f3000151050009a210033b610023a50002170400176350006b60000a1000034f320028104002c4030021721001a10600166150011a600031100002b4030034e03002b502001ff060017221000aa03001563500024040000e030023230000ee510020723001b102002c6030029e100018a300020620000e505000ee02002bf300007b600004f2100271030034f420012b31001e705002ce5400294030001b040029502001b203002be54002ba410033b500007a6000161030032e100011a50001e60500004040007b50002ae2600294010034f520029a100012b600011b320005e25001e7140006b400029e54000ee52001e6130018106000440000152210033a40000aa06001aa400015605001a1050021a41002a2050034404001622100131040004e53001c20600121040010a40000eb2100304050011a51002be500024a030000e020027a500002f0200171060021a20000ef5100136030027703000010000176210005b300004503002da6200161060008b600008b50002410400136240011104001510200126240010104002cf54002d704002bf54000a6040018105000d6100021b20000da61001b62100116140005b04000d71000231040014106000e1030001e650034f120010634001b734000ee42000ba210029f540003603002d7050011b20002bf410015621000b70400024000017102002d406001a730002a605002b5000000e510016102000e6030021a50000d7040004401001110200151060029f41
  | 8 => 0x101000050400001050000e4100001040000e3100004000000e43000070200006010000f5300001000000e500000f010000e3200001020000f500000f310000403000050200004010000e540000e400000e030000f540000f410000e2100004050000f320000f420000f400000f5200004040000f020000e0100005000000f210000e5300000000000503000040200005010000f430000f030000e5100005050000e020000e520000b210000f5100001030000e420000603
  | _ => 0
def Z_U (s : ℕ) := bar 54 (Sgen 54 9 xs_U PT_U) NN_U (idxGen NN_U HT_U) id pool_U s
theorem z_U_0 : span (Z_U 0) 0 0 = true := rfl
theorem z_U_1 : span (Z_U 1) 0 0 = true := rfl
theorem z_U_2 : span (Z_U 2) 0 0 = true := rfl
theorem h_U_3_0 : span (Z_U 3) 8 0 = true := by decide +kernel
theorem z_U_3 : span (Z_U 3) 8 0 = true := h_U_3_0
theorem h_U_4_0 : span (Z_U 4) 12 0 = true := by decide +kernel
theorem h_U_4_12 : span (Z_U 4) 12 12 = true := by decide +kernel
theorem h_U_4_24 : span (Z_U 4) 12 24 = true := by decide +kernel
theorem h_U_4_36 : span (Z_U 4) 12 36 = true := by decide +kernel
theorem h_U_4_48 : span (Z_U 4) 12 48 = true := by decide +kernel
theorem h_U_4_60 : span (Z_U 4) 12 60 = true := by decide +kernel
theorem h_U_4_72 : span (Z_U 4) 2 72 = true := by decide +kernel
theorem z_U_4 : span (Z_U 4) 74 0 = true := (@span_join (Z_U 4) 36 0 38 (@span_join (Z_U 4) 12 0 24 h_U_4_0 (@span_join (Z_U 4) 12 12 12 h_U_4_12 h_U_4_24)) (@span_join (Z_U 4) 24 36 14 (@span_join (Z_U 4) 12 36 12 h_U_4_36 h_U_4_48) (@span_join (Z_U 4) 12 60 2 h_U_4_60 h_U_4_72)))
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
theorem h_U_5_492 : span (Z_U 5) 5 492 = true := by decide +kernel
theorem z_U_5 : span (Z_U 5) 497 0 = true := (@span_join (Z_U 5) 252 0 245 (@span_join (Z_U 5) 120 0 132 (@span_join (Z_U 5) 60 0 60 (@span_join (Z_U 5) 24 0 36 (@span_join (Z_U 5) 12 0 12 h_U_5_0 h_U_5_12) (@span_join (Z_U 5) 12 24 24 h_U_5_24 (@span_join (Z_U 5) 12 36 12 h_U_5_36 h_U_5_48))) (@span_join (Z_U 5) 24 60 36 (@span_join (Z_U 5) 12 60 12 h_U_5_60 h_U_5_72) (@span_join (Z_U 5) 12 84 24 h_U_5_84 (@span_join (Z_U 5) 12 96 12 h_U_5_96 h_U_5_108)))) (@span_join (Z_U 5) 60 120 72 (@span_join (Z_U 5) 24 120 36 (@span_join (Z_U 5) 12 120 12 h_U_5_120 h_U_5_132) (@span_join (Z_U 5) 12 144 24 h_U_5_144 (@span_join (Z_U 5) 12 156 12 h_U_5_156 h_U_5_168))) (@span_join (Z_U 5) 36 180 36 (@span_join (Z_U 5) 12 180 24 h_U_5_180 (@span_join (Z_U 5) 12 192 12 h_U_5_192 h_U_5_204)) (@span_join (Z_U 5) 12 216 24 h_U_5_216 (@span_join (Z_U 5) 12 228 12 h_U_5_228 h_U_5_240))))) (@span_join (Z_U 5) 120 252 125 (@span_join (Z_U 5) 60 252 60 (@span_join (Z_U 5) 24 252 36 (@span_join (Z_U 5) 12 252 12 h_U_5_252 h_U_5_264) (@span_join (Z_U 5) 12 276 24 h_U_5_276 (@span_join (Z_U 5) 12 288 12 h_U_5_288 h_U_5_300))) (@span_join (Z_U 5) 24 312 36 (@span_join (Z_U 5) 12 312 12 h_U_5_312 h_U_5_324) (@span_join (Z_U 5) 12 336 24 h_U_5_336 (@span_join (Z_U 5) 12 348 12 h_U_5_348 h_U_5_360)))) (@span_join (Z_U 5) 60 372 65 (@span_join (Z_U 5) 24 372 36 (@span_join (Z_U 5) 12 372 12 h_U_5_372 h_U_5_384) (@span_join (Z_U 5) 12 396 24 h_U_5_396 (@span_join (Z_U 5) 12 408 12 h_U_5_408 h_U_5_420))) (@span_join (Z_U 5) 36 432 29 (@span_join (Z_U 5) 12 432 24 h_U_5_432 (@span_join (Z_U 5) 12 444 12 h_U_5_444 h_U_5_456)) (@span_join (Z_U 5) 12 468 17 h_U_5_468 (@span_join (Z_U 5) 12 480 5 h_U_5_480 h_U_5_492))))))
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
theorem h_U_6_1344 : span (Z_U 6) 12 1344 = true := by decide +kernel
theorem h_U_6_1356 : span (Z_U 6) 12 1356 = true := by decide +kernel
theorem h_U_6_1368 : span (Z_U 6) 12 1368 = true := by decide +kernel
theorem h_U_6_1380 : span (Z_U 6) 12 1380 = true := by decide +kernel
theorem h_U_6_1392 : span (Z_U 6) 12 1392 = true := by decide +kernel
theorem h_U_6_1404 : span (Z_U 6) 12 1404 = true := by decide +kernel
theorem h_U_6_1416 : span (Z_U 6) 12 1416 = true := by decide +kernel
theorem h_U_6_1428 : span (Z_U 6) 12 1428 = true := by decide +kernel
theorem h_U_6_1440 : span (Z_U 6) 12 1440 = true := by decide +kernel
theorem h_U_6_1452 : span (Z_U 6) 12 1452 = true := by decide +kernel
theorem h_U_6_1464 : span (Z_U 6) 12 1464 = true := by decide +kernel
theorem h_U_6_1476 : span (Z_U 6) 12 1476 = true := by decide +kernel
theorem h_U_6_1488 : span (Z_U 6) 12 1488 = true := by decide +kernel
theorem h_U_6_1500 : span (Z_U 6) 12 1500 = true := by decide +kernel
theorem h_U_6_1512 : span (Z_U 6) 12 1512 = true := by decide +kernel
theorem h_U_6_1524 : span (Z_U 6) 12 1524 = true := by decide +kernel
theorem h_U_6_1536 : span (Z_U 6) 12 1536 = true := by decide +kernel
theorem h_U_6_1548 : span (Z_U 6) 12 1548 = true := by decide +kernel
theorem h_U_6_1560 : span (Z_U 6) 12 1560 = true := by decide +kernel
theorem h_U_6_1572 : span (Z_U 6) 12 1572 = true := by decide +kernel
theorem h_U_6_1584 : span (Z_U 6) 12 1584 = true := by decide +kernel
theorem h_U_6_1596 : span (Z_U 6) 12 1596 = true := by decide +kernel
theorem h_U_6_1608 : span (Z_U 6) 10 1608 = true := by decide +kernel
theorem z_U_6 : span (Z_U 6) 1618 0 = true := (@span_join (Z_U 6) 804 0 814 (@span_join (Z_U 6) 396 0 408 (@span_join (Z_U 6) 192 0 204 (@span_join (Z_U 6) 96 0 96 (@span_join (Z_U 6) 48 0 48 (@span_join (Z_U 6) 24 0 24 (@span_join (Z_U 6) 12 0 12 h_U_6_0 h_U_6_12) (@span_join (Z_U 6) 12 24 12 h_U_6_24 h_U_6_36)) (@span_join (Z_U 6) 24 48 24 (@span_join (Z_U 6) 12 48 12 h_U_6_48 h_U_6_60) (@span_join (Z_U 6) 12 72 12 h_U_6_72 h_U_6_84))) (@span_join (Z_U 6) 48 96 48 (@span_join (Z_U 6) 24 96 24 (@span_join (Z_U 6) 12 96 12 h_U_6_96 h_U_6_108) (@span_join (Z_U 6) 12 120 12 h_U_6_120 h_U_6_132)) (@span_join (Z_U 6) 24 144 24 (@span_join (Z_U 6) 12 144 12 h_U_6_144 h_U_6_156) (@span_join (Z_U 6) 12 168 12 h_U_6_168 h_U_6_180)))) (@span_join (Z_U 6) 96 192 108 (@span_join (Z_U 6) 48 192 48 (@span_join (Z_U 6) 24 192 24 (@span_join (Z_U 6) 12 192 12 h_U_6_192 h_U_6_204) (@span_join (Z_U 6) 12 216 12 h_U_6_216 h_U_6_228)) (@span_join (Z_U 6) 24 240 24 (@span_join (Z_U 6) 12 240 12 h_U_6_240 h_U_6_252) (@span_join (Z_U 6) 12 264 12 h_U_6_264 h_U_6_276))) (@span_join (Z_U 6) 48 288 60 (@span_join (Z_U 6) 24 288 24 (@span_join (Z_U 6) 12 288 12 h_U_6_288 h_U_6_300) (@span_join (Z_U 6) 12 312 12 h_U_6_312 h_U_6_324)) (@span_join (Z_U 6) 24 336 36 (@span_join (Z_U 6) 12 336 12 h_U_6_336 h_U_6_348) (@span_join (Z_U 6) 12 360 24 h_U_6_360 (@span_join (Z_U 6) 12 372 12 h_U_6_372 h_U_6_384)))))) (@span_join (Z_U 6) 204 396 204 (@span_join (Z_U 6) 96 396 108 (@span_join (Z_U 6) 48 396 48 (@span_join (Z_U 6) 24 396 24 (@span_join (Z_U 6) 12 396 12 h_U_6_396 h_U_6_408) (@span_join (Z_U 6) 12 420 12 h_U_6_420 h_U_6_432)) (@span_join (Z_U 6) 24 444 24 (@span_join (Z_U 6) 12 444 12 h_U_6_444 h_U_6_456) (@span_join (Z_U 6) 12 468 12 h_U_6_468 h_U_6_480))) (@span_join (Z_U 6) 48 492 60 (@span_join (Z_U 6) 24 492 24 (@span_join (Z_U 6) 12 492 12 h_U_6_492 h_U_6_504) (@span_join (Z_U 6) 12 516 12 h_U_6_516 h_U_6_528)) (@span_join (Z_U 6) 24 540 36 (@span_join (Z_U 6) 12 540 12 h_U_6_540 h_U_6_552) (@span_join (Z_U 6) 12 564 24 h_U_6_564 (@span_join (Z_U 6) 12 576 12 h_U_6_576 h_U_6_588))))) (@span_join (Z_U 6) 96 600 108 (@span_join (Z_U 6) 48 600 48 (@span_join (Z_U 6) 24 600 24 (@span_join (Z_U 6) 12 600 12 h_U_6_600 h_U_6_612) (@span_join (Z_U 6) 12 624 12 h_U_6_624 h_U_6_636)) (@span_join (Z_U 6) 24 648 24 (@span_join (Z_U 6) 12 648 12 h_U_6_648 h_U_6_660) (@span_join (Z_U 6) 12 672 12 h_U_6_672 h_U_6_684))) (@span_join (Z_U 6) 48 696 60 (@span_join (Z_U 6) 24 696 24 (@span_join (Z_U 6) 12 696 12 h_U_6_696 h_U_6_708) (@span_join (Z_U 6) 12 720 12 h_U_6_720 h_U_6_732)) (@span_join (Z_U 6) 24 744 36 (@span_join (Z_U 6) 12 744 12 h_U_6_744 h_U_6_756) (@span_join (Z_U 6) 12 768 24 h_U_6_768 (@span_join (Z_U 6) 12 780 12 h_U_6_780 h_U_6_792))))))) (@span_join (Z_U 6) 408 804 406 (@span_join (Z_U 6) 204 804 204 (@span_join (Z_U 6) 96 804 108 (@span_join (Z_U 6) 48 804 48 (@span_join (Z_U 6) 24 804 24 (@span_join (Z_U 6) 12 804 12 h_U_6_804 h_U_6_816) (@span_join (Z_U 6) 12 828 12 h_U_6_828 h_U_6_840)) (@span_join (Z_U 6) 24 852 24 (@span_join (Z_U 6) 12 852 12 h_U_6_852 h_U_6_864) (@span_join (Z_U 6) 12 876 12 h_U_6_876 h_U_6_888))) (@span_join (Z_U 6) 48 900 60 (@span_join (Z_U 6) 24 900 24 (@span_join (Z_U 6) 12 900 12 h_U_6_900 h_U_6_912) (@span_join (Z_U 6) 12 924 12 h_U_6_924 h_U_6_936)) (@span_join (Z_U 6) 24 948 36 (@span_join (Z_U 6) 12 948 12 h_U_6_948 h_U_6_960) (@span_join (Z_U 6) 12 972 24 h_U_6_972 (@span_join (Z_U 6) 12 984 12 h_U_6_984 h_U_6_996))))) (@span_join (Z_U 6) 96 1008 108 (@span_join (Z_U 6) 48 1008 48 (@span_join (Z_U 6) 24 1008 24 (@span_join (Z_U 6) 12 1008 12 h_U_6_1008 h_U_6_1020) (@span_join (Z_U 6) 12 1032 12 h_U_6_1032 h_U_6_1044)) (@span_join (Z_U 6) 24 1056 24 (@span_join (Z_U 6) 12 1056 12 h_U_6_1056 h_U_6_1068) (@span_join (Z_U 6) 12 1080 12 h_U_6_1080 h_U_6_1092))) (@span_join (Z_U 6) 48 1104 60 (@span_join (Z_U 6) 24 1104 24 (@span_join (Z_U 6) 12 1104 12 h_U_6_1104 h_U_6_1116) (@span_join (Z_U 6) 12 1128 12 h_U_6_1128 h_U_6_1140)) (@span_join (Z_U 6) 24 1152 36 (@span_join (Z_U 6) 12 1152 12 h_U_6_1152 h_U_6_1164) (@span_join (Z_U 6) 12 1176 24 h_U_6_1176 (@span_join (Z_U 6) 12 1188 12 h_U_6_1188 h_U_6_1200)))))) (@span_join (Z_U 6) 204 1212 202 (@span_join (Z_U 6) 96 1212 108 (@span_join (Z_U 6) 48 1212 48 (@span_join (Z_U 6) 24 1212 24 (@span_join (Z_U 6) 12 1212 12 h_U_6_1212 h_U_6_1224) (@span_join (Z_U 6) 12 1236 12 h_U_6_1236 h_U_6_1248)) (@span_join (Z_U 6) 24 1260 24 (@span_join (Z_U 6) 12 1260 12 h_U_6_1260 h_U_6_1272) (@span_join (Z_U 6) 12 1284 12 h_U_6_1284 h_U_6_1296))) (@span_join (Z_U 6) 48 1308 60 (@span_join (Z_U 6) 24 1308 24 (@span_join (Z_U 6) 12 1308 12 h_U_6_1308 h_U_6_1320) (@span_join (Z_U 6) 12 1332 12 h_U_6_1332 h_U_6_1344)) (@span_join (Z_U 6) 24 1356 36 (@span_join (Z_U 6) 12 1356 12 h_U_6_1356 h_U_6_1368) (@span_join (Z_U 6) 12 1380 24 h_U_6_1380 (@span_join (Z_U 6) 12 1392 12 h_U_6_1392 h_U_6_1404))))) (@span_join (Z_U 6) 96 1416 106 (@span_join (Z_U 6) 48 1416 48 (@span_join (Z_U 6) 24 1416 24 (@span_join (Z_U 6) 12 1416 12 h_U_6_1416 h_U_6_1428) (@span_join (Z_U 6) 12 1440 12 h_U_6_1440 h_U_6_1452)) (@span_join (Z_U 6) 24 1464 24 (@span_join (Z_U 6) 12 1464 12 h_U_6_1464 h_U_6_1476) (@span_join (Z_U 6) 12 1488 12 h_U_6_1488 h_U_6_1500))) (@span_join (Z_U 6) 48 1512 58 (@span_join (Z_U 6) 24 1512 24 (@span_join (Z_U 6) 12 1512 12 h_U_6_1512 h_U_6_1524) (@span_join (Z_U 6) 12 1536 12 h_U_6_1536 h_U_6_1548)) (@span_join (Z_U 6) 24 1560 34 (@span_join (Z_U 6) 12 1560 12 h_U_6_1560 h_U_6_1572) (@span_join (Z_U 6) 12 1584 22 h_U_6_1584 (@span_join (Z_U 6) 12 1596 10 h_U_6_1596 h_U_6_1608))))))))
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
theorem h_U_7_984 : span (Z_U 7) 12 984 = true := by decide +kernel
theorem h_U_7_996 : span (Z_U 7) 12 996 = true := by decide +kernel
theorem h_U_7_1008 : span (Z_U 7) 12 1008 = true := by decide +kernel
theorem h_U_7_1020 : span (Z_U 7) 12 1020 = true := by decide +kernel
theorem h_U_7_1032 : span (Z_U 7) 5 1032 = true := by decide +kernel
theorem z_U_7 : span (Z_U 7) 1037 0 = true := (@span_join (Z_U 7) 516 0 521 (@span_join (Z_U 7) 252 0 264 (@span_join (Z_U 7) 120 0 132 (@span_join (Z_U 7) 60 0 60 (@span_join (Z_U 7) 24 0 36 (@span_join (Z_U 7) 12 0 12 h_U_7_0 h_U_7_12) (@span_join (Z_U 7) 12 24 24 h_U_7_24 (@span_join (Z_U 7) 12 36 12 h_U_7_36 h_U_7_48))) (@span_join (Z_U 7) 24 60 36 (@span_join (Z_U 7) 12 60 12 h_U_7_60 h_U_7_72) (@span_join (Z_U 7) 12 84 24 h_U_7_84 (@span_join (Z_U 7) 12 96 12 h_U_7_96 h_U_7_108)))) (@span_join (Z_U 7) 60 120 72 (@span_join (Z_U 7) 24 120 36 (@span_join (Z_U 7) 12 120 12 h_U_7_120 h_U_7_132) (@span_join (Z_U 7) 12 144 24 h_U_7_144 (@span_join (Z_U 7) 12 156 12 h_U_7_156 h_U_7_168))) (@span_join (Z_U 7) 36 180 36 (@span_join (Z_U 7) 12 180 24 h_U_7_180 (@span_join (Z_U 7) 12 192 12 h_U_7_192 h_U_7_204)) (@span_join (Z_U 7) 12 216 24 h_U_7_216 (@span_join (Z_U 7) 12 228 12 h_U_7_228 h_U_7_240))))) (@span_join (Z_U 7) 132 252 132 (@span_join (Z_U 7) 60 252 72 (@span_join (Z_U 7) 24 252 36 (@span_join (Z_U 7) 12 252 12 h_U_7_252 h_U_7_264) (@span_join (Z_U 7) 12 276 24 h_U_7_276 (@span_join (Z_U 7) 12 288 12 h_U_7_288 h_U_7_300))) (@span_join (Z_U 7) 36 312 36 (@span_join (Z_U 7) 12 312 24 h_U_7_312 (@span_join (Z_U 7) 12 324 12 h_U_7_324 h_U_7_336)) (@span_join (Z_U 7) 12 348 24 h_U_7_348 (@span_join (Z_U 7) 12 360 12 h_U_7_360 h_U_7_372)))) (@span_join (Z_U 7) 60 384 72 (@span_join (Z_U 7) 24 384 36 (@span_join (Z_U 7) 12 384 12 h_U_7_384 h_U_7_396) (@span_join (Z_U 7) 12 408 24 h_U_7_408 (@span_join (Z_U 7) 12 420 12 h_U_7_420 h_U_7_432))) (@span_join (Z_U 7) 36 444 36 (@span_join (Z_U 7) 12 444 24 h_U_7_444 (@span_join (Z_U 7) 12 456 12 h_U_7_456 h_U_7_468)) (@span_join (Z_U 7) 12 480 24 h_U_7_480 (@span_join (Z_U 7) 12 492 12 h_U_7_492 h_U_7_504)))))) (@span_join (Z_U 7) 264 516 257 (@span_join (Z_U 7) 132 516 132 (@span_join (Z_U 7) 60 516 72 (@span_join (Z_U 7) 24 516 36 (@span_join (Z_U 7) 12 516 12 h_U_7_516 h_U_7_528) (@span_join (Z_U 7) 12 540 24 h_U_7_540 (@span_join (Z_U 7) 12 552 12 h_U_7_552 h_U_7_564))) (@span_join (Z_U 7) 36 576 36 (@span_join (Z_U 7) 12 576 24 h_U_7_576 (@span_join (Z_U 7) 12 588 12 h_U_7_588 h_U_7_600)) (@span_join (Z_U 7) 12 612 24 h_U_7_612 (@span_join (Z_U 7) 12 624 12 h_U_7_624 h_U_7_636)))) (@span_join (Z_U 7) 60 648 72 (@span_join (Z_U 7) 24 648 36 (@span_join (Z_U 7) 12 648 12 h_U_7_648 h_U_7_660) (@span_join (Z_U 7) 12 672 24 h_U_7_672 (@span_join (Z_U 7) 12 684 12 h_U_7_684 h_U_7_696))) (@span_join (Z_U 7) 36 708 36 (@span_join (Z_U 7) 12 708 24 h_U_7_708 (@span_join (Z_U 7) 12 720 12 h_U_7_720 h_U_7_732)) (@span_join (Z_U 7) 12 744 24 h_U_7_744 (@span_join (Z_U 7) 12 756 12 h_U_7_756 h_U_7_768))))) (@span_join (Z_U 7) 132 780 125 (@span_join (Z_U 7) 60 780 72 (@span_join (Z_U 7) 24 780 36 (@span_join (Z_U 7) 12 780 12 h_U_7_780 h_U_7_792) (@span_join (Z_U 7) 12 804 24 h_U_7_804 (@span_join (Z_U 7) 12 816 12 h_U_7_816 h_U_7_828))) (@span_join (Z_U 7) 36 840 36 (@span_join (Z_U 7) 12 840 24 h_U_7_840 (@span_join (Z_U 7) 12 852 12 h_U_7_852 h_U_7_864)) (@span_join (Z_U 7) 12 876 24 h_U_7_876 (@span_join (Z_U 7) 12 888 12 h_U_7_888 h_U_7_900)))) (@span_join (Z_U 7) 60 912 65 (@span_join (Z_U 7) 24 912 36 (@span_join (Z_U 7) 12 912 12 h_U_7_912 h_U_7_924) (@span_join (Z_U 7) 12 936 24 h_U_7_936 (@span_join (Z_U 7) 12 948 12 h_U_7_948 h_U_7_960))) (@span_join (Z_U 7) 36 972 29 (@span_join (Z_U 7) 12 972 24 h_U_7_972 (@span_join (Z_U 7) 12 984 12 h_U_7_984 h_U_7_996)) (@span_join (Z_U 7) 12 1008 17 h_U_7_1008 (@span_join (Z_U 7) 12 1020 5 h_U_7_1020 h_U_7_1032)))))))
theorem h_U_8_0 : span (Z_U 8) 12 0 = true := by decide +kernel
theorem h_U_8_12 : span (Z_U 8) 12 12 = true := by decide +kernel
theorem h_U_8_24 : span (Z_U 8) 12 24 = true := by decide +kernel
theorem h_U_8_36 : span (Z_U 8) 12 36 = true := by decide +kernel
theorem h_U_8_48 : span (Z_U 8) 5 48 = true := by decide +kernel
theorem z_U_8 : span (Z_U 8) 53 0 = true := (@span_join (Z_U 8) 24 0 29 (@span_join (Z_U 8) 12 0 12 h_U_8_0 h_U_8_12) (@span_join (Z_U 8) 12 24 17 h_U_8_24 (@span_join (Z_U 8) 12 36 5 h_U_8_36 h_U_8_48)))
theorem h_U_9_0 : span (Z_U 9) 1 0 = true := by decide +kernel
theorem z_U_9 : span (Z_U 9) 1 0 = true := h_U_9_0
theorem base_U : ∀ s : ℕ, HasCircuitSize 6 f_U s → 10 ≤ s := by
  refine prove_base 6 54 9 f_U rows_U xs_U pool_U NN_U HT_U PT_U
    ⟨pt 6 0, pt 6 27, by decide +kernel⟩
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

theorem lowerAll (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361929409482578221381780827537408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  obtain ⟨s0, hs0, q0⟩ := q70 6 (fun x : Fin 7 → Bool => (340282361929409482578221381780827537408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 1 true t
    ⟨asg 7 53, by decide +kernel⟩ ⟨asg 7 2, asg 7 55, by decide +kernel⟩ h
  have m0 := yn (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) _ s0 q0
  have e0 : (fun x : Fin 6 → Bool => (fun x : Fin 7 → Bool => (fun x : Fin 7 → Bool => (340282361929409482578221381780827537408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x 1 true)) (x ∘ (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6))) = (fun x : Fin 6 → Bool => (18445890856847147008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by decide +kernel
  rw [e0] at m0
  have hl := Leaf927.base_U s0 m0
  omega

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.V_meta_112838__k11

theorem PEqualNP.Outside.V_meta_112838__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361929409482578221381780827537408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361929409482578221381780827537408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_112838__k11.C, by simp [PEqualNP.Outside.V_meta_112838__k11.C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_112838__k11.lowerAll⟩
