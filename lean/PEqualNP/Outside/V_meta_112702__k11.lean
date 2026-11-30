import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112702__k11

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

def f_U : BFn 6 := fun x : Fin 6 → Bool => (18437886961818533888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def rows_U : List ℕ := [7, 11, 12, 13, 14, 15, 15, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 35, 35, 37, 37, 38, 38, 40, 41, 41, 42, 42, 44, 45, 45, 46, 46, 48, 49, 49, 50, 50, 51, 51, 52, 52, 52, 39, 43, 28, 29, 30, 31, 47, 28, 29, 53, 30, 54, 31, 55, 28, 56, 29, 57, 30, 58, 31, 59, 39, 43, 39, 53, 39, 54, 56, 43, 57, 43, 58, 60, 47, 61, 47, 62, 56, 53, 57, 54, 58, 55, 59, 53, 54, 60]
def xs_U : List ℕ := [0x399ce7f3336b198c63f3336b, 0x5e35adfc3c731e318cfc3c73, 0xeabe0f557ffde03e0f003ffd, 0x957ff0bfd5fe003ff03fc07e, 0xffeb5a3fffbcffc0003fff80, 0xffffffeaaa43ffffffc00000]
def pool_U : List ℕ := [0x30140ac3b16832, 0x142c034300d44f, 0x68180bc5d0ec46, 0x9c080403316039, 0x542f0543f0fc3f, 0xbc060883f0fc37]
def NN_U : ℕ → ℕ
  | 3 => 0x2
  | 4 => 0x19
  | 5 => 0x12b
  | 6 => 0x555
  | 7 => 0x3e6
  | 8 => 0x33
  | 9 => 0x1
  | _ => 0
def HT_U : ℕ → ℕ
  | 3 => 0xb422bed353a82593
  | 4 => 0xf47a57fad81a7ee6c9ca47cbbe914155ba617fc4b73ae7e3ada38b12a553427d8800d7178303ac6a779fe5a67054d3226a9b31905afc7af85ad53b9b54f3e34c53be73474703946043d218a942ce2a603911518735b328382dfb16e80a6a049d0028aada
  | 5 => 0xff77699cfe491baffe0206aefd4d3dbffd24c4fafc76bde9fbfdd9bffbc34e7dfa269236f9bb3e1cf9a7c631f8efe4b9f8c28b05f846be1ff7abc019f6ab1890f5d20d50f3784140f2984e52f1593aa3ef93e560ef6085afeecaa069eeb9b06dee205050ed3bc0d2ebeac359eb998977ea3bf470e9edd8e7e8621a06e7fecad0e7795517e6a5f831e65a1429e597e4d7e246495de1c188a4e121beb0e04a39bee001a92dddb36d43dd3168efdbe08c7adb69f23ddb32a7f6db11cf85dac2fc6eda7879e2da021c3ed90b600ed7b1e087d69f6233d5dba6a4d5327dead43bf221d438a714d3cbdd82d3672dbad2ad1199d2a8271cd193d49ad101e37dd03f8cadcc0efb52caaa4d16c9dcbe37c995a936c8b247fcc842ae75c80a8d65c7848b8bc57cfc3dc4b04753c445cbd2c3c5b657c20b05ffc1e53a50c14bd5c4bf4ffaadbf4b36eabebe9fe0bc9cedf8bc46a615bbb36f98b7f2ee99b75444beb5f3b45fb544e1bdb4424d8fb3774d2eaf19a029ae54633cae501aacac113d92abf8972aabdddc46a9ffb396a881c017a80bee7da7a2ff5aa6fb6c7da57f51eea4bfc209a3b8df5ba392cb39a371de3ca33e289da1c8e9eda1a6d255a13ce7f49e30d5e69e1a7c619ca579769afca4f89ab9fcde97c2e5fa972f3110971040ff96d4bf4c961a770794cdb05494c72b1594a8e9bd926616ce920d90e6900771578fd71d8a8ea613258e8fc9438e89f6978e825ba88c7302078894b718884e7cbe852e9f5583f70a1683d53938831f041883040b2282c3ef3f82b8bd3c819d229680ff20e57f8903d27f41a0567f02c53f7d76e5a77d7393517d6d69b17d5bb3767d49c39b7cf85c0a7cdc782f7c82d6247beb62cd7a444a9a7a27753e78f6752a77e74ec277b6335a77758142769dac347632bdbe75b4c03a73ecb4337394b72c72487e536e354c906da43bfe6bf0e7ec6ae0776d683e80a667c2204e66c8efd866c5ea7365dca375650c304164daf9ad6430dc2963d45f53620a816b61e6ea3f610c177d5f9bd0945f81ccbd5b3587fd5ad2e4515a80321d5a6ec3cf5a5aa0715a406d1a5939896f5933f8be583c7f0956f12b77563de72854df697c5456e268539fe096529c85045297d7b252219ab6510bc0fa5019ea2a4f7aae764ee8eaa84e4ac1654df687434dca67104d8d6b834d30c51e4d2a4d1e4d24771c4b6c2ad54923180f486acf3e46cea0024617dc3045e352a8430f0812426a1c8441c031ce4113d74e40aa4ee840a2d7ee400e17f83fa6f9fe3d9b709a3c1373fc3bff56f43b613f063a2e675e3937de863882bce838142b7b36d5996734a0e2d5345a9ba632cae29631bc95142fa4917e2f2eae202e61c4b02d19edfc2ce6868d2c9fba052b82356a2b5b33902b17760d2a4c23f929022aad28dd16a227e6777127953eae2645fa09259c49572587d24a2424792e24212afb241e6b7a2258ba1120d227d21fcd7e8d1dc3ae7c1d42145a1d267ae91bcf1fcc1b7a36e21872181216ac42a41643cbdc1577896514980ef2119dc66c100b0f150f4a7b1f0c367a760b45b58b0ad5318f0aa46d9c0a80525109e2af820964281308773bb208383aff0836ea57080869ca07603a6f07193a9e06ca9f1f06388f03042994e40263e0690255702b0139b73b012f99c000a35d6c008f5fb2
  | 6 => 0xff827b02ff8176f3ff4c4d42ff1d38fcff0d8b5bff070afafeeaf1b9fece326ffebabc81feaac157fea82648fe7e2051fe6674effe4ae418fe2e550bfdfa318afdf8eaa0fdd68374fdb860f1fd93bba4fd6d6170fcfe6b89fce5f36bfcc60d7afcbc0199fcb80ce3fca96a51fc3aab03fc2e34e4fc28cb8cfbd99c31fbbbacf4fbbb80eafbb72042fb725379fb47c7b7fb2fe989fb008f0dfafec13ffad38e81fac83a5af9b59a6bf916e487f8844020f87c2c69f83dc8f2f82af8fbf8264b59f7fc83b9f7f05eadf7e8a91ff7dd8a75f7d86b15f7c9b2ddf784ca67f777d70ef70ed1b5f6ddf5d4f6d7ac05f6706ba9f66b7a18f6221469f600ef81f5ebbefef5dfaa79f5db1eb3f59f9659f56fdf73f5562a44f4c46458f479dd59f40e3ad5f3ccf4acf3aba485f36263b5f33af421f337a386f3197f4ff31725eef3146961f2f35025f2ccb847f282bf88f27bda2ef251c788f23ea32af23dac18f206d98af180d4aef17524c2f13f4d13f1202c99f11b3b08f09457fef08564f2f080159ef06feae6f0413ad4f02f3a14f02014cff00c232cefd578bcefd1a14defb1591aef96bd9cef8f22f8ef8187e5ef802324ef76d363ef5605a7ef54b1edef3b5135eebb20f1ee7b5badee506960ee3986dfedf32e00ed501af0ed13229eecf66437ecbd0bc3ecb82bb9ec9bb9beec7e7493ec6e649ceb0fc117ea81dfe0ea776eb5ea681571ea51fd80e95c6cb1e958a80be9281ee6e8f89f0ee8db462be8b42d78e8878949e86a6e12e7ea9418e7df1714e782a64fe76cccb3e76496ebe73b4920e7281568e6cafb07e6b2bd0ae6b178ace65e7c08e64f0641e63d5f4fe5ae328be5ac8b66e5a75576e57b24cee4ed4456e4d97109e4ab922de4830832e44f5416e43e2618e416b684e37e90fce350daebe347bac0e3364928e2e4f3c7e2ce612ae2b20e08e2adedcae28045a1e27d1690e25c9711e2483753e234ae2ee20808e9e1f13b0be1d7d658e1a3df1be10191a5e0d719f0e0d07f01e0cf8ce5e091378ae0549a76dfb538c5df571e10df33fff1deb7f4aadea42db1de643e08de50a5a8de39135eddd2269addcb0600ddc0c7c1dd61cef8dd3c1b16dd3a5f64dd33a3dadd0d2b61dcc3f0a2dcb71413dc133c94dbca6010dbbf2bd2db92e052db803ff1db645984db426a9ddaf3e85cdab5e5d6daa9736eda9ab7e9da761ae6da6558e9da3148f7d99c63d9d99aa1f4d97d4343d91782a2d8bf4521d8a90e98d8a4640bd819e998d806e668d80592aed7ca047cd7450415d7014a21d6f5cf7ad6b9a8aed66f2ed9d5fb45b5d5ce949cd5b8ec05d58baefad55870dad54dd06cd547f542d5116686d5043c8ad489b5dad4647ebcd45ea913d43bd9cbd435965ad4352f18d40d67dbd4022154d3f5d2cad3da9845d3a43c3fd35581e0d3284f76d2ddd365d2b463ded2aa8e7dd20d4d72d1eacc8ed1b54bf3d1b3a4ced1961176d1795765d164df2bd144fe03d068acf5d055da61d01f3738d005d7b8cfcb4adccf60aad4cf5e2656cf2c680bcf1f1b8cced5385bcec0ed6cce7c26adce7a6704ce3432e4cdcf48eecda04ffbcd9e3c63cd5c72eeccfe00abcbe878e4cbbc522dcb79ca76cb66e65fcb3dda32cb3b963ccb1a0a63cb12ca6ecadef71dcacef828cac7dac7cabf7de1cabde30eca402cc6ca026a20c9dafa8cc957dcc5c8e2a8cbc85010ebc8308609c8210780c820db19c800b4d4c7e94c17c7dd0c84c7c357dec7bb17bdc7b09f6ec773cd2fc75b50cac7553d01c72cb3fcc7093456c6f1ed02c6a1d151c65eaf48c650f474c638625fc61b3933c5f8a00bc5e4849bc5c9cb53c51b6218c4e3d1fcc4ab7d73c4a1680cc49cdc46c4811654c40411d9c3c81ec0c3bb3d26c39a5bcdc3966aa2c3902641c301961bc2ec8978c2e90fd5c2e229b8c2db39abc2d4ba17c2ca0477c2c034a2c277f9c9c273d6d3c26788d1c256ad48c248efb6c22153b3c20651abc204fdf1c2040e31c1f407afc1df8d3dc15cf7c5c15c8179c11017e5c0c35829c09ba876c0961bfbc093cd76c065c27bc061a4a5c03e1bd0c03d3319c0176c9abfe1ea2cbfb9aeacbf92ba1abf7eaa62bf77a1bbbf22b8afbeeb0f44beb203c0be47e75cbe4166bebe383551be13fb49bdfa51bdbdf8d603bd09481dbcfa5bfcbcc5c9f3bcb3cf21bcadebeabc5cf3c9bc490aa8bbc9bd4cbbc6f969bba99143bb86a926bb5cb6eabb3e3a2dbb1df537baa312ebba6b0233ba5223edb9cf0f52b9a4486fb9664831b94f7b0eb8c4444bb84f8f92b823ccf1b81cccefb81c4212b76f9350b75bde31b6c37782b68b66c7b5db86b1b5aee16cb5362488b5342eeeb4e5eedeb4ba1a90b402be0ab3e79d5bb3dfc171b316ff42b30b568bb2fa262fb2f9caafb2c35b16b276a5fab26a667bb264bd18b236060eb231d40bb1ce888db19bd30db1733872b1305ed0b12d2842b0e9ffc6b0cfa8c3b09993ebb000bcc4afe3efdeafba1517afa17535af2306b0aee94320aee89913aed49866aea6ecd3aea59919ae9a3313ae89d186ae8152c2ae7af03bae5f849bae5bf071ae144e7eadf25652adec56eaade9a228ade03482ada1508cad7bbc82ad7a5b6ead488056ad2666eaac8461c8ac661da4ac4b3c8eac444c81ac39ee63ac174e2cac09b9e8abe40411abe04410ab6d7780ab5bba3daab9c54daab96664aa792abbaa41fd84aa21bce9a9c855e1a9a0aa1aa97f3386a9546a49a9458917a8e84276a8c4f3e4a8ad53dda8a7b20da87a580ea83fcccca7e2ae8aa7c36e7ca781b5e9a73f026aa6e46d75a69ee2d4a68aa3cfa686bafea62dcd0fa61d5a43a6025fd8a5854bd1a57a86f4a571c44fa51dc4d7a4fe8bbfa4c1dd37a4a450d1a423e657a3fc7959a3f54a07a3adf4f0a39ab398a36ac080a3547651a3472daba32c81e6a2cf5b07a26b7a78a23d1106a22a7ae9a1e2cbbaa1a1a985a1935d9ca18d3281a17fd1e0a16b5364a12c5fb9a0ccc340a095d77aa05312faa04f9951a04284cda02296049ff9f43c9fc505839f40cc609f1a2de89f14cca19f0dfd039ecd62de9eca747e9e83d21c9e6eb34a9e6d8e739e613ccc9e4587b89e38ed739e13d39a9e06002f9d7ede7f9d50e3019d45e5c19d41e0079d198ed69d0631ef9cc45b909cb3304d9c91cacf9c81b2c99c554baf9c301cb69c14b4e79bcdcfee9bb5c7f79b9ae6e19b77a0999b4a131e9ae007fd9a963b1899fa674d99df3ae299a47501998230239969cf9a9928f36d98b7c9fe9887dfa8985255f697640c899742a79f97413450973a44439723870996e361f9969cc51a964aa7d1963316049628d6519615398795ddd38995affc9a95864cee956f227d954956e694de985594dbf0c294c76d2694a43259949e620d9498dc6e94300dd5940c9afe934d338792b9663e9299eb7f921dbb2e92005b7b91ff5415919c99bd9153a2b09095e52f900d44cb8ffc636f8fefe32b8fd1d7a18f5b8fb98f339b4e8f19de198ec9e7208ec2c7ac8e6fd6bf8e6287038e49c56b8dc552c98d9e3cff8d4557568c4ee7d78c226a738bddd5bc8bab0f228b910b4b8b758cb48b67f6f78b178a568b10f0ae8afa5a0b8ad1cd998abafd458ab638258999037d892ee535892e18598912209088e4c28388660602883a69d0881138a187e6708c87d7614f87a2b1e687a200498772926286c3c7b086acfe9c8690dea3866773cb865a1b82861d9bc485e876b185c74b468589498b8574b4f68567878684e85d6184b4d281845fc75c844db2c9835c455183484db88306240f82eb42f982a88e5a8251c139823bbb7d8232970f81e582a581e1b74481798c2b814420d381409f9380864df58076a5168063a553804dbd18803f4ea87feb25047f3f8d7e7f227eb47ebc0f497e7806f67e3f4a827e20033e7e0d68027e09298a7e0774e37daf90157d60114f7cdbc0167cd77c227c8976d07c7da24e7c72fc837c27c6ba7bf3dac27bbfc83b7bb170d27b39d2387b2d47ed7af25b317ae69eab7aabf0be7a5a984e7a29931079f0198b79dc6c9679a14f48794b248079322bbe78c438fd788b307e7860800b782bac2f7818045077cabeda774c8fcd77339bf67726cb65771f1d8a770173737676338a7671448d76180803760314b77543f88c74ed076274eb376074b56b0174870bb4743ae06f7436cd787424101b740301e7736bde0673474a42730d843472ac70127297f80b7267e66e71dfc5f671bd4df8717bce5e71370f6570c7872370c6e767709f4a30707f414d706ad289701879f76fe632cc6fe3df496f74a8716f41bf646f3c60336ef25c616e1facf36e021c146de8d0ac6de13abb6ddbf6c06dcc11a86d85eda06d6fad916d5b1db16d47b8fb6d4383b06d10a81d6c9eee376c8aa4136c8217456c6f07166bee2a4a6b76d9b96b4e57586b394fa96ae9cfd56ad931606aaca1696a489c8269f1805469ea90476929729a6909f2b468fd6ca568f02f6968dff1b168de958a68d5112668bb52fa68a6813d684ed50c682fede7681f6e8167876937676a3b2d674ca439671a692d66c843df66a7b92a668fe9966630003565c5dddd6590d990653393dc65331c626531dae264d6f71a63f1ed7563b783e463483aa6630d374d62da73d162bb8859629b3e9462960f9a626de18761f76b3561da684c60d245b560c6d12260b9c3ee60759ecd603c68975fff07165fd0beaf5f9bd0945f8455105f7caffe5f65eafd5f4e63aa5f30d8315f1cc6885efff5075ec452c45dd4892b5d8f5b545d82024e5cd4f0dc5c7ebff65c71ebf15c71c6205c6e54985c6052705c5326575bb19d095bb160c95ba8433b5b48d8cc5b1281de59e8542359e7b1a25977c3ac597413b459573bc359412aa75930220e590a3ca958511229581fd8b057fe7fe457d2661a5710136057088c0e56921b7c564b644d55f899bc55a8b64c55380163552b546c5505a3b954c009a9547efe5554659a70545e716d53de838a53dced4053b6363453b57672538c709a530f194c5306993752f2e64552ef9aac52c5c70a528d4dda5276f9a652747aa9522a1e2451fb165351ae4d66517db467514b81f5512efd6350d6744e50c00ad95086d1524ff2a1714fce9f3d4fb77e6b4f9fabf24f95a5444f12bdd24f0f36204ee019ac4ed06cc74ed053e24eac1c034e8241a64e6ac5454e420df84e30d6654e276c554e0bd9774dd249b54d9136564d7a96f04d796cf04d47af704d3d35844d1639f54c74b7404c324d504c2dc18a4c249b2f4b7a209c4aa84bf64a9d77794a445b6c4a10d6024a0ee5824a0be471491c55e1490eef3c48c76dd94885d95e4885359d487fcc61487d35914878e66b487102f24827f10147e1b8f247cae89e4772cf7046f86e2a46ee22c546df806a46dce6eb46d45c1f463ed08e4636dd8a4614aedc460c49c845ff5b9d45efab2245e1c5cf45d9cf79457edd14457a63284548440f4522a6e14511561144b15b56443f64494424316a43b74f1b43b0ae884318e49e430a695342c4bf7a429934e4428a0fc9420fef2a41b83b7c41956da541891fa341707998416aa56340ee917e40c73c7c409186bf405d761c405497d93fc6dfdf3fa6f9fe3f9814bb3f9035d43f87d9683f1fcff13f11c9223edf16143ed8baf03e9467423e7ef9903e30550e3df6fd883ddd6b033dda50a03d2da48a3cf0a7193c3c7e063c3794473bdbd7173bc13eab3badb8a93b840e593b232c4f3ac87fc13aa402b73aa1f6ed3a75d59f3a44b5123a43425d39fd98ce39f7f64939d4bf90397a7a3c396f49783937b2133901d13938877fad387bd0a8383966b8382a792f380ef46d3763a48b3760dfcf37316345371a92f136abcb3f368415c536527861364f000c36421717362b08cd35fe694435c7954035a47f6e34ec5ff234cafb0d34a816b5347251343470e95a343615b0341990273417a85833f3abc033dec71433b471cf338d023b3379e8d83374f74732f53c2d327be8dc322141e831f23c8f31ee65ec31e8df3731e1243531d2e2c831ca53e13137fda5312f9f1a3119d312310b92f8310918a930bd2e70303e3bd130074dd32fe678e32fe3ed5e2fd9ffc82f4dbe382f146e0b2efbb16f2ef130652ecd69c72ebbc2962e913d382e7812642e622faf2e5134f82e47be222e2f17542e27a8902d9c870d2d8f2ca62d5be8262d4872512d1421d12c98a0272bf604782bb0561c2b7f898f2b391ac92b30122b2abf55f62a6271ad2a5c61012a32cad52a07c0e429c688f229c641ea29ba78a7298a5f042959565e293d97dc2904014728ffb47028efb16e28d5074c28c69e2c28baf834289bc3f328875c66287bd46d284e53d1283eadaf2828505b27de51af2761b63226c13ae726bb4fcc26b243e125e832cb259b8bbd2591c16a25917c4e2566883e2503dd152500b57b24eade4b24319297242da9d52429273823f19b6823d0fe9023bfa1912371c86a236eab832367f937233a0de523371d5622c05cfe2286f22f2272a626226f07c52244e68022264b39221b9fd521f37c3921acf66f218e3913214852612140ba542120ee002104628c20fde9f020f71e3320cba3eb206932822041825a202b7dc82015e6a81fcb73b21fbb8b371f9831e11f941ba31f74faef1f1ad0b31ed866c31eba74bc1ea2b3c21ea19a621e81bf5d1e7e7ba61e6fe09a1e6aef091e1e524e1deb33ef1dd9fc301dc3ae7c1da48de61da111e21d959cff1d8da60d1d7b22bf1cf6e9e61cded6f91cbae1621c9930cb1c93e47a1c3e7e371c3b8f9a1c2cb1e11bdb593c1bc2ad4c1bb1fe7f1b9218361b165b861af6fb141af5a75a1ad4832f1aa2d8a81a9f46ad1a7b34a21a48848d1a18e8e31a182fb719bb0edd194f8bb91925000d18ef1c9218b82e9418a9dc38186d663b1858f4821834ca18182876c917bc1c70178e97e9178ad98e1753583b16db0762162d9e0d161c644415b85f3a15a4788a1578a9e0154ab1ca150b1aaf1506cdd814ddf98014bc80b414ae42af1471a329140ca39c13ec303c13dbcdd1137a5d901352b969130671f812c2693412b8a1a512abe77f1290d8dd1290942d127f538812670d01125f5b8c1257adf412513e921250efe91243314311b11a1b117988de110513d9104c879a101d64000fe6a57f0fd7b87e0fd79d4c0fd3c98a0fb467870fa21de50f765e800f60c8d30f278a590e86ffba0e63688e0e5df0f90dae81080d98e5370d8e48630d38b35c0d3204370d29af140d28b4670d0874440cf559a60ce21d820c22a92b0bb0264e0ba2324a0b7c5c340b2582850b1d6b130ad092a20aa9cd2a0a7599130a63e1db09eef10009ce90b509cadef5099542980993f0f708d4994708690fae082387920807d8e707c5db490781e033071bcfca071a7edf07029af006ecb87606c6eb110683a75f062c1d240620024b0617105306084a4305ca7af1058fb7ba05441e7904fe282804a23ab3049eb1f00478fc3b04600dea045eba300445837b03ef9b4f03ddcc9a03ce5f5903a296f503950ed003949da60391f2f6038d5e69037909c10363eee6035a71a3031702280305f06702f7010502b799d7023ba66b023342480231329d02084bf801d192e8018bd6cb018aea180155728a00b27827009b22fd009ad6840092433b003f78aa0033bfc7
  | 7 => 0xffc1d827ff8176f3ff4da53eff217debff0d8b5bfeb6b003fe81b6f6fe6674effe4f19a1fe190869fde263c7fd008328fc6ca260fbbb80eafb70bf8dfb5a5db5fb3d1993fb1308fdfa82c0fafa627c96f9f305c8f9b59a6bf99679d5f8f2a6f9f8cdf1fcf8073f77f7e4ba68f7e0df59f71e7f42f6d7b7e5f6b35d37f6963b81f5efee1af5e6da88f5c958f1f5c63d17f5a787aff590cecdf590390cf575c669f4fb6e8df4e21e04f439b153f40f7c4bf3ccf4acf3c885fcf37233e2f351e788f316db9ff3041eacf2e6c248f2e5ce5ef2751d7ef273c2cbf2480725f23dac18f2316d77f229b6c5f1e9c322f1c0b403f0d55437f0b5acabf08d4f90f033cd65f0328e19efd578bcefa34582ef802324ef413dc4ef3b5135ee99df76ee96e363ee6ef529ee4f07b3ee34b931ee024c2dedefcb10edeb6a68ed992066ed5b1605ecfc8480ecf4908becc67b9cec89ba31ec62734fec5eac1aec149305ebb10121eba86677eb3fe0e9ea88d05eea84b698ea51fd80e9b4c486e9a9b45fe99640bde9452847e9123ffae909c715e83c3320e8213c38e81d9c4fe813f49fe80f68d9e7ddb4bbe66995fee64f0641e5ebc7c2e51733a5e503fdf7e500a7e7e4f90085e3ebd3d0e3c77a71e3c3e9bee3bf1face35476bfe34d26b5e2cfca14e2cd5d3fe20808e9e1bb76c8e0ed67a4e0b3be5de0af2023e040cabbdfd815c6dfd77632dfcecdd5df907cebdf75a1d9df5900f0defa8beddee69527de682ba4de4f6112dde989c9dd91e1f8dd3dfee7dd396fa0dd287c43dc45bd1edc1ba34cdc151efadc133c94dbf41bfedb426a9ddb234a07dac9a100daafcb4cda8f8b3cda1b22b6da1133edd9b7c14ad8e70730d8e5c2d2d8bf4521d8a4640bd8994ab9d8854375d7b81a89d79f6863d754a3dcd704d39ed6839e3cd65dc2bdd613e9d8d5ac9231d5a1254dd57ec820d53f4c2cd51070d3d49fac21d4861176d3ffbed7d3139411d3031ebbd26a125cd253b084d22ffb94d21c2f31d1e416fdd1b54bf3d171d3e8d15f8dc0d11e4d0dd0da0712cf6df867ceeb860fcee1cb92ced73b20ce99f792ce433486cdc35501cd283282ccc93740ccb6398bcc7cd65ecc62c2b9cc5f9056cc2d7783cbf583ddcba600f1cb7d3413cb36c27dcadd58beca8ad3dbca7d3e7dca567a7aca4ef8b2ca402cc6ca2b30aeca210c30c9fed726c9e31134c9dc89b7c9408908c907fa5fc8ce4339c8acadf2c888f687c8210780c73e2808c7190c65c6f452d1c6918f19c647ebdcc64761c6c638625fc6184d55c5faa001c5eedfa8c5e2813cc5487339c539e5e1c5121d8bc4e3c58bc4ab7d73c49c9f83c48c5cddc39a5bcdc34ad7cac307f5cfc2ae124bc29cf71bc264feadc233f175c21aa561c1e16aa8c1dfe754c196a393c1178a3bc1087b39c0fa5800c09b155ac093218ec065c27bbfe3c684bf7c0938bf63390dbf50e997bf436416bf0a3823bee83c36be5edd34be2fa8e1bdfd0ec8bd6fe062bc490aa8bbdd471dbb60e005bae00bbbba63f029ba106e81b964b8eab9420aa3b913bb13b8f51fb4b8c40badb8977004b892f96eb7f4cec8b7d8a0dab7ac314db7a152b5b792ac53b744f39ab6caa20bb6a40411b668b6b8b65ddc7fb6324a16b628cf21b5dd7d5db560d7a7b54c723cb54b62c3b53e89fbb50f13c7b488da84b43680cab4175317b3e7a33eb2ffd973b2f9066ab2f25356b2b75417b28861cab27265f6b236ee39b18f1ad2b18786dbb11877a8b0f57a85b0f1b3d9b0e64de6b0c9c67cb03e6afbb01b6144aff94388afee4aebafa17535af82549faf0b6b44aef85213aee94320aeb2aafdade88410ad7f5334ac4b3c8eac444c81ac252bebabfe72fbab960ed6ab83c534ab6a5275ab5ef30cab4a7d7eaaec30e4aad4fa27aa792abbaa042830aa002fe5a96018d4a9017564a86e6eb6a8561a80a8329f50a82f1424a78102b4a766219ea75b084ca757c14da6e57094a6e256a6a4e54825a4c365a1a480df95a423e657a4176b97a40fd9c4a3db9bd6a3374d91a2cf5b07a2ab1d79a24f83c6a22783a2a1921796a15bc218a12841d8a0d99b79a097b9e0a05d120ea0050b899fd09b969fc505839f7ed2469f5ab1109f28fcf29ed8a8549e38ed739e19ccdd9dfd52fd9de70e819db912d09d6d5aea9d6980829d1326cf9d0814889cff44b69cfc93ed9ce7618b9c8ee6139c3ab56f9c3338b09be41d919bcdcfee9b9ae6e19b876e849b7bc64b9ac720f39aae9d5f9a38679c9a2df0009969cf9a993729be9918380d98c79abf98b502be98b4f8609895e6a198631de6985255f69836a9fe9833356097f9c561975196e696a81cbb964aa7d1964075409629942d960eb5a095f7e00f955e5e4f954956e6952a3650950f1f3b94fa1ff294cfaf4c94af53bc937a2ca9936d3b069309634f92b110a69138d4719133937e90b074ec908460c5907a31e68ffc636f8fe5ea5d8fdb3fe78facbc618f8a5ac38f5b8fb98f339b4e8f27800e8efe20928eef241b8ed915608e6466dc8e32b2be8def142c8dc323ee8da1153b8d4cfd508c370bde8b1cf8898b1429ff8b0ac83b8ae78a3f8a87a9a98a5c7d5189d92299899fdfde898811ef892e1859890ef7c388b5ec4a889e510f887ef1f7884983ad8840564f87fcbe4087d41f6287d1f4b387a200498782dfb3875c1ea486e6ccce867088c286340e13858b161f8589498b8534d27585138d9284fd23088424e3a08400dec983fefe0f83f0dad683ee2fa2839f674c838cd30983484db882eb42f982e9c0db8251c13982478ea88232a0a38230ad95820e9c3d8200baf981fef97781e75b798037273d800fb7a98007d8fc7fda353b7ef156017eb0087e7e6332c87e5598367e37c6817e0774e37de8544d7dab00b37d1f442e7cc3b72c7cb07be97c7276257c23ed9b7ab4e4fc7a999bfe7a8c49177a1abab279d2315879ad4b087991aead7928ccec78e5a8aa781852107805969d77fb956c77f07fef77ee590077ad368577342ac67707338f7701737376fd18797651f5fc763c62cb75889d137575747a7540bc5774b2659f749d596874860b5f74509d15743ae06f742972fc7424101b740a868873d88ddc73d80c80738767f672ea968172e7f92f72e5a3ea72b5578d7297f80b7278d775726b1ef6721c0dbe717bce5e71602e23714d1f8d713ecca571043c7070e24ad570d86e077053d5296fe3da3b6fcd18646ef25c616ed33bcb6e86c3166e86348e6e73e9616e4100546de091eb6dd87f916da4506d6d7c4e5a6d47b8fb6d26a5576d034e4a6cfaab066cf4f1396cbf2dec6c7cacd76c0fe90d6bd764216b4f5a276b2569306af86f696a970cf26a925cdb6970ebd26951171168f0c14468495d996846c10168463b9b67ef705967c3c4c967c0cdce67aa6bf6672db85f6714138966185a5a65d769b865a1a04f6590d9906522c73c650c656464fa0a8264cc62606402aed463d3045e6384ce55633d55df633b442e63029b01629b3e946277c2bc62409f476232a82e61eebd9b6195ecaf6111bf9f607929046063ddc06051613f5f8927665f7c03215f55f2b55f4e63aa5f4694d75f4317105ef1afe95ec3d10c5ebeee395ebe21025eb6616b5e1d4d4c5df558e15cdd5dd15cd4f0dc5c829c5a5c43174f5c25ca7a5be72ed25bd431cc5b66257f5b48d8cc5b29b8365aef9d205ad9e07a5ab96a955a4819bc5a3f573f59e8542359e495c85941eabf58b281905876207e581df32757efd5ec57a33c7b56be7bd35663bddc56147afe55f899bc55f69a2d55d7861855beec3955a5d1fa55915c6c551bdd0554f7daac544b071e544890b7542dc2fc54001fc853b03ef652503d1b523496bb51f538fd518fbc6a515976d95129e0a451137ecc50f45e3650e206f04ff002444fc212504f01e1204ef8a6964e313bf04d8da17b4d289ff04cf1fc674cd7a0594c249b2f4c057a994bc3d39f4ba2a1064b96ac374b886dbe4b669f674ab48fa44a7bf58f4a79628949e7a7ab49ca8f1949862c4a489383454885d95e484a935d482ce3e247f7759847e991de47c6916d46f86e2a46f6b68846f5ce1e46e0f9e246d45c1f46ca298e46b3487b46879ab64681945d465fbeda464670a74614e71b45ebaf3045c3310645c0b2804548440f452923794527306b4511561144f57c4d437f0e4343125aa842c303b442b0ad47429934e44237e6e2421b946641ff019741a7228f419875d44161878e412e495740d059e3407e99044044dafc403d8bf13fd6f15b3fa53d3d3f5fad033f3f123a3f11c9223ec907e03ebe31933e9467423dd3b3c73db419f43d96d5d23cb11f833c1fd8663c09768e3bed99843bbe06a83aec550e3a690eb43a4f35c73a0ca60139e5844239cc7ec0393ae12c3937b213392000163908a64538d337fb387bd0a8383966b83836f30337c8e0af37a98757377c8e3537471feb373e2fad36e21cb1368854403674964d366c298935d92db535c0114435a08a753541580733bc9164339112343379e8d83374f7473322dba432f53c2d32b104de3298886c325d39ee322c4f253218d3a131f6e0db31e8df3731c9bea13189f422313c686930e1a6f2308be7b02f7b0a4f2f2980aa2eebed902e2ff5952e10213d2d118c282c9c0fa52c98a0272c778c832c45d8652c2c90aa2b91ef032aa9921029dc8f9e29c688f2297b282828e01565288ccd94288549ba287362d12871f5aa27bddf1427a710c22752242226f931aa26c9873426b3fe6a2631c7042559d77b2527197e24d0b92724bc274724ba574f243192972415f7d8240842752403954223cffa172384f93723744acf2367f937231444b6223537ee21e832bf21cf3ab321a8f29a20e187f420bdfa47209679d5207f80362068a3cd2056ccb2201d5d651feb9e371fbb8b371f941ba31f88128d1f74fb0d1eccea4d1ecab4a21e977c031e5ca8551e2b54301dd9fc301db66a401d4405721cf474281c97f3af1c73ec811c1bfc0e1bd3bc651af306f81ad4832f1abd98ae1a2a1f4619ed492a199e879d199e77eb199287b3197a7592194f8bb9194f86d219306b231799086b1779e7d5170eef4116ddde1a15c26ce915ac7b8a159619b215304c7214aff5981444ad361427a7771420637a140a01a212c2693412af96a011d55c7811b7e295113dae5510cebf5d10ae463a102e95ba101d11400f3978c30f07812f0eef2b880ed0246a0ec2ea510eb9c2920e498dc20e1fb7640d82231c0d2d28b00d28b4670caf7ec80c79d39b0c3645f60bddcb860bc619890b790b330b2366b80ac90b8d0aa9cd2a0aa1039e0a6e4a160a4282bd0a0921110986703b093cf37d09388ed7090b69f108fb8d9008e2320608def45408db04a108ab746d08238792076b1a7f06cb7729069e2f4c0640edc2061b10ba05e8feba05e2a9bf05d327a805850ee4057fffcd054a49330512173c04b1732a04b069870486b83f04600dea045eba30044935d70440ed5403ecb46d0391f2f6035a71a3028f002d028cc03f02564ead021970b801e8b1ad01d083df01b6f9c001b4b46901920703013b8a08011fbd8d00ee20dc00ed384400b89e6e008d58a8
  | 8 => 0xf4e21e04f37233e2f2480725edefcb10ea88d05ee66995fee3ebd3d0e040cabbdf5900f0db426a9dd8a4640bd7b81a89ccb6398bca567a7ac9408908c4ab7d73c48c5cddbf0a3823b6324a16b50f13c7afa17535ab4a7d7eaa042830a2ab1d79985255f6975196e6936d3b06892e185987a200498782dfb38251c1398230ad9581fef97774860b5f74509d156ef25c616402aed4633b442e5ef1afe95bd431cc5129e0a451137ecc482ce3e2464670a745ebaf30421b94663d96d5d22527197e1af306f81799086b101d1140
  | 9 => 0xc4ab7d73
  | _ => 0
def PT_U : ℕ → ℕ
  | 3 => 0x52240001223
  | 4 => 0x1d243007b215011735000692040039350001121500f43500050232001c215011d3400037214001521400a523000eb34000f02150090350001121400d73400056230007b23200ce350003424000e821400372320050234
  | 5 => 0x20d10003d920403d62060514214054d206052f2050368206036721500ac243046621504f7230033620502fa2150528624035f3010243350015b2050232350033620604c6232022035003cc212021133002fd20504c220503352140136210031621404ad205016e10402fd206049d23502df206047f350015522102aa21402e421402c821502df204033c206033a215029e21501d0360045e20102c8214010f206045821402ee21503442060316215026722100a72350546350005620502f5a500090205046621401a2360003522104153500274215038221502792050449232040a2150279206016a3500167360008ea4204ee35000a91040442320042f24100fe210027421404a4201022f215028e21502a920602f5623020c2100022220027f35003cf231022f214053a203027b206004a323017520605133130249215028c301039061503d72100382214015620600c3360008d23004a720601b8205042b201009e3500350206050271302ee21300c22400052210016a214042735001cb720037521403eda0401832140062301015b206008eb510183216004321001e82150525214011c205028a30501b8203008830301ad215044e20304b522100352060137206015f21401bb206012721504863600294350013720501c4206029423500d7330028e2140409313044231000a1221017820402b020603c020500de20500cd205040830104d7204020da0303d620300d3215015f21500a7232009d232018825000be2150130215008d232048a310010f205049b2150547240013c215011330100be214012d213008721403e633001092040087216039d2030051206045821000e52060156221026c21500b4216047430100d821600852140052214005120500c220600b7215024f205044730101f9301039a302031f713022d2060072205053a205042f312008521501ac31301bd21403fb30101aa21001ad214010b215036231000de203020a21500cd2040512206005c20502c920604e42250344205014430203f8350049d35004f72320522206051220404ab330000322500a7240038836000b1215029830103c4206044533005137130004204020da02014821405412160514215048b215013021400a9100038e35001932260494215049b214052f20604a021402cc330049421401176150440301010f221010b21404c220603473600522204011c24104d7206043421504ad2060071720001421504c321500b421504d9301002124001e821000a521004b321504412150303340010a226042a214048e213029e21403f0206007220400ac3500156243003121003f02050235214044e206039d20503cc21602aa350046a206040a216038b225010f243042822502ee214041d205042420603752150131202021e210006133000852130526330053c214001421403682050163310016e10003ea205054b206
  | 6 => 0x33f205017a2030005206035021601c0350037420503b5313028d70502bd2060079f04036b203015a2210353a50013330502d9a5001b0e34029720402b02050274216032e22100a110502c620603a0615027f61002c622102ad20503a9312026022101557300039350028b2060392205039922103d861502bc216030f33000d0104008ef03033f2040160330039521203af205027ae53015a203006b23202b12100116e540087a1202cc206024c21603aef5402b62100267216011520500a1100015c72000871050143720025f20702c4206012410402a52060024205015572002a522103d524203a4b61039a2150175214031421002b821403ad36003bc205011010000791050078105018e303035b20403e41000060702024f207016d21403cb2420102303018a33002b020602c222101342040267215010e330037d31402ad204010c105018137000c7223025f206002510000f4a42033d20303222030355a52005cb40022a2210251e53004fa030101105037f22503bc22102d8203027421500141030353a5100c73300267213036720402262320392204032736003b1231030921600a11030349a52024f206030b221020523102d9f23016f33003e4103033a35000e230303de10300e810400c021403b1205021521602242060303b6000c120400871020173330028034001b522402e2a400005204021e2060273212018c72403d81030087104034861500a5203032fa34015336003583030228e53030730300fe100035b20501ce350006c240027c21402cc22100f8730022810002c7614027c210022f204017d714007910400bfe0300d01050024203022420500ce350016034003b720302d9100020c20602732060394221036b221021e205003c10500d0e02034b20603792320224204027421001da22101512040010a600033105035e22102d3206021e2030265216026022500f872002ad22103ae10301363600087a140049221027922102fe21400f4b50004fe05020c205017334002f81000323212000b330016f3400243e300367221031822103a0103019a3500350215019ab5000db21502bb22100a872002f8a5101b122100151050014101031e33001db206030921302b220601bf61002ea35003a8303039d70601d4216036720301ed33003a2a13009e3040005205028d615036a20402f720400212040054221023d100039b20300a110402c133001d822600bc72100d010000bf10000cd21303d8a1203e1102022f20503de101029bb020130b50010f360027af3401e9207030b33002f562501bb2040243f40003c10301ed221038a2210079e5402ad605008822103b523203292210327221032fa5000b9330031d20400fb360003310401d822502fe215035f20303da330032c23101e9206031a21202c7a63022e100002510401942370229a6001de221020d33001cc330035510003152210215214007810402e222101db205006c2210251f34017a221007010503cf321014222102d320401b0e5302d9b4002bd204030921503b233000141040185623035510302b5a62018ca40020624002cb2040353102031a21300de33003ae10502a5204006710501e720702f800001e72210310252030f221009d203026c226031c2040348103026b20600d23500116e04005f10003de10203a0101015d221029ca500244221017820603e4104004ea3201812320010a6200f4b51018921601bb206010ca2000cb35002d9f53016220403de104017b2060036204033b33003ad321029f714001a22303af2030070e0403d8102014f22101eb22601e920500e81000175216003ca12019f215014d33003c122103d810400322040229b5202c620500871000228f340389105016d216031262503aeb0200b63500318204018cb500368221018921502d82210079e040117205027a10003d01000303340022f20603e220302f1706030e35003d530300043300043340007e21402d3205000d224027fa120196225003c10402a520502cb206001835000b9340036d10502be22103ae1040116e5001c320702d322102f334001ba2160308103006a221017b205033f206017e70302cb22100251050016203009322103a0104027f61501ae20402b22050175215003d20301ab20701cf312014620703c520301bb221035510502f8102031f20503531050393221000b304016d215001410503a4a53027aa50031a20503e0a31011220603e5a43001a30300d622303e533000e5e05019f216026b20303a4a6203ad305000030302b2221019622603491050348101010622101ec615036a20600d0a1500f122103662210297212035b203012c30302a723203bc204014620603cb70303e41050166303004ea5003e11050258625029f71502b5a6103de105039e204027af54028b22100bb205017c34003c030302d9102019d22102a720502cc204017322101fab6000f521203d8105030f3400066330012020702ad20302c420301ca100005a33001f410003d0105024361501e3b0101ec70503812040229a3403ad30403d2324038b3300119330016e20301a930303aee540111207030f350008ef0401bb2030045203017335002b02040355102004d330026f30401b0f34024d2250078a14035310100f923701202050251f5403aea12028da6100ce3030302b40015833000da2120048204026c2250353103026b20501de20302972050087a1501562040349102009f204022963601be2040379605015a204009c205029cb10027624201202060399203034910303481040273213011120600e5a0303c62030078a13030110500db21603a0105036220300c120502b320302e322102f810500e5e0400a3350029c10300b222100a3b5001be20500d921601f4a1203273300317303024361403b910000c722603e0a500367205030d2210228f5400c323200dc22703a4a6003c5205037d31303b662502fe21302c7232012d34000a921300ef22603b62260107205012821202bd232023f231000f10001f461502d9105031e36001f4f40037c303027f1030085350022422100dc2260078a150128206027a103020bb61039e203036d1040229a5002ff203000333003e1a05000136000a520603081040079100033522403a0100026e102031d2060128213030110302f810100862130070e03031030300d9215035c350020c221026f36001c221002f8103014430302591030015b0102f51040107207035510401e720602a8221008222103531040312224036161502c6204023f3300251103011520402e510402a4105034910403481050116f0402f8a50034123201ff22101bf615001e304032fa3102b5713024310300ef227003d22103e5b5003c0350023d103029b10502d9103004fe0403aee340087a130313614030921402b322101d9221036220501a8221008921603ba221037920600d0e0303aa36003a4a31016333000c4216002820300d0a130156203005a221019c625008ee040117204007e216022810303c9221011220400f72040038221036b20401fa3400079e50008ee030278210039636002a0710028d71500f720601b0f54006e20702df203027a105001510003aea1301eca610374206004423202c7a6201172210313105034810003e1a040213102007e215026e1050159330014f240030521302a410303081050269105029720602c2203017b606006e20500342210206a500301104024636002cc20301d5210031d20502eb213029c104005330302f8104020ba6001c720403ab30402f510500bfb020139330009821602cb205003f23701f410300d0a140251105017731401622120143a50014aa6402d9e5302ce2500165360004f100030861503c120502e510500e5100001d213001122102a2301003a2320314215023d10503a4a51032c2060067100018c625027f102025d2100313a1302b22040376230031c203008c221027f10403e110001bb60502d91040224203027a1040114330008c203031e3400201203017d6150251b01030810001c320500b06030228105026e103031520402c6203004a215028f213001a22602a135001222050244340027aa51007220402732050276703007821503ae100007622603e1a03011432001bf103032220402cd615025910400da204013930401b01000213105031222501fd36001b0103004a2140251104013330303e220602a6221002f2050209105019622402a410403c321303792040298223005e20702431040202105002420601feb5001e420300c021603b120402602240078100029c105007f20301f4101002f204005520703c5206035c303026b204010c6250173360008e1000244330020b2120293303030233000d1100000822100f72050101625020622102b821503b622103c4216027ae540228104030735001e3105025033000bfa04016a206004a216032734000bd34003b120602a072000e5f05027aa0101e310000282060045207032b33001da2030028221027d30301ec715027f105014aa610116f54003f2070390205039e20602be205009c20603b235000773050134206027a1020021206002122101332420213103003310001ca105022922100bd330002f20603a6205026e10403a12270251e5402d9e2302c220403aee5302691040117231036c204008b21601a8330015c71001bd105002420400e2304029c720010e23103e1e0401f410201b41050112205025910503d57030017303038f205025810502d0303032c2040010b5001f410401b010503b72050381206037823203a2a1503a620702152130361214037820303a122601a6105027c215008030400c1206004eb5203762370395204003f230014310302233030243105031b20303aea15037a20700d0214038f207023d10400d06140229a3203b720403782050228e54036220601161000072203017022102606250349a1200c42150078a12034061503792050143b1003a4b52026022601f82030342212036b20602c7b4001b824003ca204007010000eb231023230301ca103016a2050231313037a20602497200343205037820703af20603af221035e20603cc20703852130087a5201bf10401bd103009f212028933003c520403812030267214002f22101db20303b23600128204036d1000361713029b10001b0104036b205039a216038910003d071000d0a12034030303b6225002422103b72060213104024971000c021500f520403aea14009e30502091040243100035e205010c103031a20403642260273204028da6001282050229b61019c104035f205003620602f43600228a50027ae34004a61401f672003b2221035e20403b3204029bb03006bb5000eb330012e330037f22603a2a1203e1e0303e0b51014e10502bd2050027206007222101f410503b5312034d207031f204036a205036422503a2100031a206026f3050115206035f20402bb2030313a1501222060314216032220603a421201ff204006d350000722103dd221032920702f7212004e2210035340034c3300215215032c20503bd221032fa02017c330014a713031222103ce3050251e34019e223021e204009c2040079f54016a20403762070252370031520601f773003cc22100bfe04003b330033d221035b2060313a1403622210374204001d330011720602803300010b610329206003533002e51000272221021621002cb203037b10001ca10401c622101b0e5403aef3402622040251a5002403700313a12020c2040135204017b20401241050362204036422703b72210174100034b207034b221002820401b822103a2a1401bf10501c4204035f20601bd10402c7a6001f77200315205031321403112250260b60017820403d810001eca6001ad21301b4104001124002dd340002f203006b615022aa400116105037e303016d2130228e34037720400f12030322205026ea500315203022d3600110105014310201cf304034d20500f4360022637003bc2060343221014310400fe105037922102d8232031222602b023102652100110a50019c105018ca41002720402213300151221014aa6202d8205021935002a7204024435001ac204002a35002d3203027021303df302020ba31024371300bfa03032b34001d022302b8216020e35002c220600e81050043703013420502d9e520389a50007f20403dea12012d330031f206031e22102a722101c7203032e207000d223002820503a9304039220603b0340013720303b23400298213017e340007861502d820702be206031310002cd7130087103002120502a720601ae203032fa6003a4a0203d233002df22101db2040385212017410502fe21601c72210349100011610402f0221021733002ac2070164221012b2040036205000030401ea303010c10403b033002cc2050322221004ff0503af20402c42050027205003c10000be10502a7605022134001d421002e6226025910001bb20503002070036221030f36002be20400b5105029110001fe340031374003d530502ac20602c22050213a50036720602ff204039a21403a4a6401d336003c3212025110001f4e3202b42210027221003620303bc203027c21603963300308a1202ad20602ef2070178205028b20702c420401be2060087720027821601222040161303032fb5102e620303182030143105036f331
  | 7 => 0x5a61000e2030009500002bb520010350001db50002ea630029a500017f01001c704000bb500029e41001f603002f221000a10500091060014e54001e4000029e42002da61000670300302050030605001be6400031060024f420028e53002c704000ff40001cb210004b50001cb60001cb510020a050005b6000064060016f400006e64000a704000ab50000ff200023f54002ba62001af400032205000e6050023f23002aa63002ba50002bb60001370300201000009b60000f5050023f520020221002c605002a621002da600005e640024a500005a320007102002ef6500061050001b400009e5300322210025e030029a510002102001bb51002a6060029404000bb600030a030023f50002f6060019e630004a61002eb600017f03001ef20001fb6000051050000b50002df650028405000fe5000011060023e40001af3000043030018e63001740200256030005b3000087300000a4000095030024b5100031040030a210004a6200041020023e410028615002bf640028f50002af65001fa600020f450023e42001bb6000001060029e500031606001ca4100087200014403003120300137040029f530007b600026a630023f10001ef540029f3100216210031e030017e520023f40001ba60002f60400007140028f1400021050009e450000b610024a61001ca01000da520001103000bb30001b221001ba210023100002940300306040032a040001104002eb50001df45002ca61001df24002f104001f2210023a510014e1300284040023404001cb01001ef40000ba60000ca600001a52001fb50002db400029f21002e1040001a610028e4000175020000b40001ee3000001040021a610006e240009e430016e3000326030009b300009b50001bf42002d104001db600008a5000031050024f620000a5100251000005e34000e6030014503001ca600029f410023e300026b30002a70600301000021b500012b40001cb310004b60002b103000ff50001de64002f6210023f53002a10400252210020a6100256210009e6500321000014e400023f31001fa63001f100002e7300032102000e2210001e6400311060001b50001c601002ea600005a3100291020019f34000410000301020021a600000b200002106002fa0300206210023000000db60002340300281030002e03000da50001e40400206060017f400018f340005a500029e510001105002f102000da60001c70100156020029400003071500302030004b04001ef300028f020007a2100284000023f21000a7030026a50002e106001ca620013100002b2210020f650026100001fa500000105002d1060017f54001cb410004703001d6260005a3000101000024a600017f230016f540026104000ba50002c106002ba300017f52001ba630015b4100021000023f410001e430013706002bb30001ef53002bb4000301050023f200000a200024104002aa03002b106002a1060024a40000ff100017f500014f15002f103002c715000940400006100014f34001df25002db03002f1050031603001ef100014f50000c1000014f130023102001e403002e103000fe40002910500107500029401002e1050028101000722100076210000710002fa21000ab60001d70300271060023e51000ba51001b621003220400235000021102002d10500206040017e42001bf62002eb40002ea61001f6210018a620009e240005a400008b60002c1050000a30002b102001ae4000141000001e240014e52002a103002b104002e3300023f30002a105000d1000014e530012a200020104002cb600017f200026106001f1020004a600029101001ee100032a210012b61000ea03002910300295030025102002ba610031105001560300015000009b400010b60002aa610019f640024106003010600174040006e620001a40002f20300281040017e500028504000e62100164040008610002ee65002a2030005a510018f640029e540030621002aa0500295040005e630023105002f10600221060028e02002340100311000014a12001d1040028e15002de650028505001440500242210024a210013705001c103002e1020008710002f60500234000029e20002110600261030005a52002d1020001e5400207060014615002be64001ee2000261020014f200014f40002d3030030603002ae65002ba210017f53002ca62002c1020008a40000bb41001b1040015b6100241020029405000ba01002b6210029e53002b1050026a610020106002a102001561000231010017403001f106000a1000028f100028e140008a300014f140006b400012a3000231030023503001f6040014f42002c7050010703000bb010029104002e1000021a500028f300001a500005a6000157100016e010014e50002db50000bb31001e1050028105000e6040023a50001910300144040023e54000af04002110400235040021100002a6040031a210029e030009f45001d1020009f24001810300256050015702002a205002a605001c10600326040002b600014f32001ca300017e40000bb510029f51001af500025a210029e31000c604001f10300201050024e620007605001f104000ea21001ba500012a400001b30000da61002ee4500212030026105001b106000ff300029f42002eb3000027030006f24002510600234050023e5300281000021b6000171020005b420014f520031a0500241050028f53002de450009100001fa61001e103001e5030029501000710000202030021a030000b600006b50001db400005f3400126100009e64002f100000ba6100231040022105001c1020010704002f603001d1050001e620031a040021a21001b1000014103001ee540001a60001c104001e504002be340031a51002a603002ae450012710000c62100191060029e400021604001c60400211050014e120006a400008a200025a04002462100051000029e23001ca61001b10300181060030a060020e65001b10200083300028e340009a230000a500006b510023f510015a500001b510004b030023e310020a030025204002a1000031a060000a60002b100001ae30001570300201020016e02001ba610010b50001e405001f1050008320001ee530002e040023f4200295050001b6000096260008a600009f50002d7030029f4300171050029e21001ef500028501001ae2000235010015b6000161050015106001de2500285000014f3000191040028f54001e1040006a61002aa06001ca21001ba4000316050018102001df400009f2500181040005a6200141010029f2000131020024e420012106001d106000b6020014402001c10500326050029e43001ca50002d100001be62000db40001f7040028e540005b410023e230023e5000094050001a41001ee40000b6040002704000e104000d1040005b50001ee50001b1050012b5000171030017503002bb50000fe100006f640030606000af030012b30000110000164000000b51002c6250032a0600027050020204000c705002350500101020024b500005f6400043040019e640002615001d1000014102000b1030017e54000760400175040001f240023f430015a600023e2100216030026a52001410400145040016e5400312050016504002ca600018e640001f400020e45000f105000cb600023e10002db600014e2000191050012a600016f01002ee640031e04000610000206030014e150014505001cb30000c605003120400076030015b40002a206000ba3000181050023e43002de6400006140009104001ae1000294020025e04002aa040006b600020a04000db30000b702001fa21001a720002840300174050017e53003020600302210008b30001de45000e10200164050015a610025606000d106002be63002aa21001ce610010f030030a04002ae64002560400217040032a0300312060017104001e505001a7100015b50000c106001ae500014f10000fe200014e14001610400151050029e52001ef4300061020014500000b106001be420028e13001ca310008b2000051030026b5000141050012a61000f400002bb510001a630014e300025a06001f2030009f400026b60001ee43000bb610024b60000b704000ba41000c6030030a05000e1050016e400029502000d1020029f010023402000a106002c1000009102002520600285030016f020032a050019e340025a050017f42002a221000db50000fe30000c1050005b400014f120014e420006a500012b600025a030008b5000174000029e010018e34002a20400312210024e640031621000f405000b10400101060016f500010f040025205000ca210001f640028e300014f53002ba600029f40001a4000023e5200252030002625001fa03000710600047040017e01000610600145020032206002ef4500326060023e200001404000e1000008b4000051060017e230009103002df450029f030017e0300026050015a41000910500202060028f400006a41003160400041060031a030024100002c70300235020015a40002bf340007a600014e34001c7020014400000e106002af45000d1050029f50002122100175050020e640026a60001af20001d4040029f5400165050017f43000c2210026b40000ba31001b6030029f23001c6020015b51000c1020016e500006a6000061040029f520028f150012b2000302040028f34000e60600051020028f13000b1050000a610028e500014501001cb50002ba400020a2100051040012a500006a52001cb6100202050017a500020a0600206050014f540014e320032203000110200326210017e200017e43002fa230000b30001af100016f30001de24001bb50001ca51000aa6100246030009e250015a51
  | 8 => 0xf540000f230000f520000f500000e400000e410000e420000f100000f4000001000000a5100004040000e300000f530000f31000000000004030000f210000f410000f2000001020000e5100005000000f300000105000040100004000000101000010300005030000a500000e54000050400004050000e5300001040000f510000e310000f4200005010000e230000e5000005050000f430000e210000e100000e4300004020000e520000e200000502
  | _ => 0
def Z_U (s : ℕ) := bar 48 (Sgen 48 9 xs_U PT_U) NN_U (idxGen NN_U HT_U) id pool_U s
theorem z_U_0 : span (Z_U 0) 0 0 = true := rfl
theorem z_U_1 : span (Z_U 1) 0 0 = true := rfl
theorem z_U_2 : span (Z_U 2) 0 0 = true := rfl
theorem h_U_3_0 : span (Z_U 3) 2 0 = true := by decide +kernel
theorem z_U_3 : span (Z_U 3) 2 0 = true := h_U_3_0
theorem h_U_4_0 : span (Z_U 4) 12 0 = true := by decide +kernel
theorem h_U_4_12 : span (Z_U 4) 12 12 = true := by decide +kernel
theorem h_U_4_24 : span (Z_U 4) 1 24 = true := by decide +kernel
theorem z_U_4 : span (Z_U 4) 25 0 = true := (@span_join (Z_U 4) 12 0 13 h_U_4_0 (@span_join (Z_U 4) 12 12 1 h_U_4_12 h_U_4_24))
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
theorem h_U_5_288 : span (Z_U 5) 11 288 = true := by decide +kernel
theorem z_U_5 : span (Z_U 5) 299 0 = true := (@span_join (Z_U 5) 144 0 155 (@span_join (Z_U 5) 72 0 72 (@span_join (Z_U 5) 36 0 36 (@span_join (Z_U 5) 12 0 24 h_U_5_0 (@span_join (Z_U 5) 12 12 12 h_U_5_12 h_U_5_24)) (@span_join (Z_U 5) 12 36 24 h_U_5_36 (@span_join (Z_U 5) 12 48 12 h_U_5_48 h_U_5_60))) (@span_join (Z_U 5) 36 72 36 (@span_join (Z_U 5) 12 72 24 h_U_5_72 (@span_join (Z_U 5) 12 84 12 h_U_5_84 h_U_5_96)) (@span_join (Z_U 5) 12 108 24 h_U_5_108 (@span_join (Z_U 5) 12 120 12 h_U_5_120 h_U_5_132)))) (@span_join (Z_U 5) 72 144 83 (@span_join (Z_U 5) 36 144 36 (@span_join (Z_U 5) 12 144 24 h_U_5_144 (@span_join (Z_U 5) 12 156 12 h_U_5_156 h_U_5_168)) (@span_join (Z_U 5) 12 180 24 h_U_5_180 (@span_join (Z_U 5) 12 192 12 h_U_5_192 h_U_5_204))) (@span_join (Z_U 5) 36 216 47 (@span_join (Z_U 5) 12 216 24 h_U_5_216 (@span_join (Z_U 5) 12 228 12 h_U_5_228 h_U_5_240)) (@span_join (Z_U 5) 24 252 23 (@span_join (Z_U 5) 12 252 12 h_U_5_252 h_U_5_264) (@span_join (Z_U 5) 12 276 11 h_U_5_276 h_U_5_288)))))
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
theorem h_U_6_1356 : span (Z_U 6) 9 1356 = true := by decide +kernel
theorem z_U_6 : span (Z_U 6) 1365 0 = true := (@span_join (Z_U 6) 684 0 681 (@span_join (Z_U 6) 336 0 348 (@span_join (Z_U 6) 168 0 168 (@span_join (Z_U 6) 84 0 84 (@span_join (Z_U 6) 36 0 48 (@span_join (Z_U 6) 12 0 24 h_U_6_0 (@span_join (Z_U 6) 12 12 12 h_U_6_12 h_U_6_24)) (@span_join (Z_U 6) 24 36 24 (@span_join (Z_U 6) 12 36 12 h_U_6_36 h_U_6_48) (@span_join (Z_U 6) 12 60 12 h_U_6_60 h_U_6_72))) (@span_join (Z_U 6) 36 84 48 (@span_join (Z_U 6) 12 84 24 h_U_6_84 (@span_join (Z_U 6) 12 96 12 h_U_6_96 h_U_6_108)) (@span_join (Z_U 6) 24 120 24 (@span_join (Z_U 6) 12 120 12 h_U_6_120 h_U_6_132) (@span_join (Z_U 6) 12 144 12 h_U_6_144 h_U_6_156)))) (@span_join (Z_U 6) 84 168 84 (@span_join (Z_U 6) 36 168 48 (@span_join (Z_U 6) 12 168 24 h_U_6_168 (@span_join (Z_U 6) 12 180 12 h_U_6_180 h_U_6_192)) (@span_join (Z_U 6) 24 204 24 (@span_join (Z_U 6) 12 204 12 h_U_6_204 h_U_6_216) (@span_join (Z_U 6) 12 228 12 h_U_6_228 h_U_6_240))) (@span_join (Z_U 6) 36 252 48 (@span_join (Z_U 6) 12 252 24 h_U_6_252 (@span_join (Z_U 6) 12 264 12 h_U_6_264 h_U_6_276)) (@span_join (Z_U 6) 24 288 24 (@span_join (Z_U 6) 12 288 12 h_U_6_288 h_U_6_300) (@span_join (Z_U 6) 12 312 12 h_U_6_312 h_U_6_324))))) (@span_join (Z_U 6) 168 336 180 (@span_join (Z_U 6) 84 336 84 (@span_join (Z_U 6) 36 336 48 (@span_join (Z_U 6) 12 336 24 h_U_6_336 (@span_join (Z_U 6) 12 348 12 h_U_6_348 h_U_6_360)) (@span_join (Z_U 6) 24 372 24 (@span_join (Z_U 6) 12 372 12 h_U_6_372 h_U_6_384) (@span_join (Z_U 6) 12 396 12 h_U_6_396 h_U_6_408))) (@span_join (Z_U 6) 36 420 48 (@span_join (Z_U 6) 12 420 24 h_U_6_420 (@span_join (Z_U 6) 12 432 12 h_U_6_432 h_U_6_444)) (@span_join (Z_U 6) 24 456 24 (@span_join (Z_U 6) 12 456 12 h_U_6_456 h_U_6_468) (@span_join (Z_U 6) 12 480 12 h_U_6_480 h_U_6_492)))) (@span_join (Z_U 6) 84 504 96 (@span_join (Z_U 6) 36 504 48 (@span_join (Z_U 6) 12 504 24 h_U_6_504 (@span_join (Z_U 6) 12 516 12 h_U_6_516 h_U_6_528)) (@span_join (Z_U 6) 24 540 24 (@span_join (Z_U 6) 12 540 12 h_U_6_540 h_U_6_552) (@span_join (Z_U 6) 12 564 12 h_U_6_564 h_U_6_576))) (@span_join (Z_U 6) 48 588 48 (@span_join (Z_U 6) 24 588 24 (@span_join (Z_U 6) 12 588 12 h_U_6_588 h_U_6_600) (@span_join (Z_U 6) 12 612 12 h_U_6_612 h_U_6_624)) (@span_join (Z_U 6) 24 636 24 (@span_join (Z_U 6) 12 636 12 h_U_6_636 h_U_6_648) (@span_join (Z_U 6) 12 660 12 h_U_6_660 h_U_6_672)))))) (@span_join (Z_U 6) 336 684 345 (@span_join (Z_U 6) 168 684 168 (@span_join (Z_U 6) 84 684 84 (@span_join (Z_U 6) 36 684 48 (@span_join (Z_U 6) 12 684 24 h_U_6_684 (@span_join (Z_U 6) 12 696 12 h_U_6_696 h_U_6_708)) (@span_join (Z_U 6) 24 720 24 (@span_join (Z_U 6) 12 720 12 h_U_6_720 h_U_6_732) (@span_join (Z_U 6) 12 744 12 h_U_6_744 h_U_6_756))) (@span_join (Z_U 6) 36 768 48 (@span_join (Z_U 6) 12 768 24 h_U_6_768 (@span_join (Z_U 6) 12 780 12 h_U_6_780 h_U_6_792)) (@span_join (Z_U 6) 24 804 24 (@span_join (Z_U 6) 12 804 12 h_U_6_804 h_U_6_816) (@span_join (Z_U 6) 12 828 12 h_U_6_828 h_U_6_840)))) (@span_join (Z_U 6) 84 852 84 (@span_join (Z_U 6) 36 852 48 (@span_join (Z_U 6) 12 852 24 h_U_6_852 (@span_join (Z_U 6) 12 864 12 h_U_6_864 h_U_6_876)) (@span_join (Z_U 6) 24 888 24 (@span_join (Z_U 6) 12 888 12 h_U_6_888 h_U_6_900) (@span_join (Z_U 6) 12 912 12 h_U_6_912 h_U_6_924))) (@span_join (Z_U 6) 36 936 48 (@span_join (Z_U 6) 12 936 24 h_U_6_936 (@span_join (Z_U 6) 12 948 12 h_U_6_948 h_U_6_960)) (@span_join (Z_U 6) 24 972 24 (@span_join (Z_U 6) 12 972 12 h_U_6_972 h_U_6_984) (@span_join (Z_U 6) 12 996 12 h_U_6_996 h_U_6_1008))))) (@span_join (Z_U 6) 168 1020 177 (@span_join (Z_U 6) 84 1020 84 (@span_join (Z_U 6) 36 1020 48 (@span_join (Z_U 6) 12 1020 24 h_U_6_1020 (@span_join (Z_U 6) 12 1032 12 h_U_6_1032 h_U_6_1044)) (@span_join (Z_U 6) 24 1056 24 (@span_join (Z_U 6) 12 1056 12 h_U_6_1056 h_U_6_1068) (@span_join (Z_U 6) 12 1080 12 h_U_6_1080 h_U_6_1092))) (@span_join (Z_U 6) 36 1104 48 (@span_join (Z_U 6) 12 1104 24 h_U_6_1104 (@span_join (Z_U 6) 12 1116 12 h_U_6_1116 h_U_6_1128)) (@span_join (Z_U 6) 24 1140 24 (@span_join (Z_U 6) 12 1140 12 h_U_6_1140 h_U_6_1152) (@span_join (Z_U 6) 12 1164 12 h_U_6_1164 h_U_6_1176)))) (@span_join (Z_U 6) 84 1188 93 (@span_join (Z_U 6) 36 1188 48 (@span_join (Z_U 6) 12 1188 24 h_U_6_1188 (@span_join (Z_U 6) 12 1200 12 h_U_6_1200 h_U_6_1212)) (@span_join (Z_U 6) 24 1224 24 (@span_join (Z_U 6) 12 1224 12 h_U_6_1224 h_U_6_1236) (@span_join (Z_U 6) 12 1248 12 h_U_6_1248 h_U_6_1260))) (@span_join (Z_U 6) 48 1272 45 (@span_join (Z_U 6) 24 1272 24 (@span_join (Z_U 6) 12 1272 12 h_U_6_1272 h_U_6_1284) (@span_join (Z_U 6) 12 1296 12 h_U_6_1296 h_U_6_1308)) (@span_join (Z_U 6) 24 1320 21 (@span_join (Z_U 6) 12 1320 12 h_U_6_1320 h_U_6_1332) (@span_join (Z_U 6) 12 1344 9 h_U_6_1344 h_U_6_1356)))))))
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
theorem h_U_7_996 : span (Z_U 7) 2 996 = true := by decide +kernel
theorem z_U_7 : span (Z_U 7) 998 0 = true := (@span_join (Z_U 7) 504 0 494 (@span_join (Z_U 7) 252 0 252 (@span_join (Z_U 7) 120 0 132 (@span_join (Z_U 7) 60 0 60 (@span_join (Z_U 7) 24 0 36 (@span_join (Z_U 7) 12 0 12 h_U_7_0 h_U_7_12) (@span_join (Z_U 7) 12 24 24 h_U_7_24 (@span_join (Z_U 7) 12 36 12 h_U_7_36 h_U_7_48))) (@span_join (Z_U 7) 24 60 36 (@span_join (Z_U 7) 12 60 12 h_U_7_60 h_U_7_72) (@span_join (Z_U 7) 12 84 24 h_U_7_84 (@span_join (Z_U 7) 12 96 12 h_U_7_96 h_U_7_108)))) (@span_join (Z_U 7) 60 120 72 (@span_join (Z_U 7) 24 120 36 (@span_join (Z_U 7) 12 120 12 h_U_7_120 h_U_7_132) (@span_join (Z_U 7) 12 144 24 h_U_7_144 (@span_join (Z_U 7) 12 156 12 h_U_7_156 h_U_7_168))) (@span_join (Z_U 7) 36 180 36 (@span_join (Z_U 7) 12 180 24 h_U_7_180 (@span_join (Z_U 7) 12 192 12 h_U_7_192 h_U_7_204)) (@span_join (Z_U 7) 12 216 24 h_U_7_216 (@span_join (Z_U 7) 12 228 12 h_U_7_228 h_U_7_240))))) (@span_join (Z_U 7) 120 252 132 (@span_join (Z_U 7) 60 252 60 (@span_join (Z_U 7) 24 252 36 (@span_join (Z_U 7) 12 252 12 h_U_7_252 h_U_7_264) (@span_join (Z_U 7) 12 276 24 h_U_7_276 (@span_join (Z_U 7) 12 288 12 h_U_7_288 h_U_7_300))) (@span_join (Z_U 7) 24 312 36 (@span_join (Z_U 7) 12 312 12 h_U_7_312 h_U_7_324) (@span_join (Z_U 7) 12 336 24 h_U_7_336 (@span_join (Z_U 7) 12 348 12 h_U_7_348 h_U_7_360)))) (@span_join (Z_U 7) 60 372 72 (@span_join (Z_U 7) 24 372 36 (@span_join (Z_U 7) 12 372 12 h_U_7_372 h_U_7_384) (@span_join (Z_U 7) 12 396 24 h_U_7_396 (@span_join (Z_U 7) 12 408 12 h_U_7_408 h_U_7_420))) (@span_join (Z_U 7) 36 432 36 (@span_join (Z_U 7) 12 432 24 h_U_7_432 (@span_join (Z_U 7) 12 444 12 h_U_7_444 h_U_7_456)) (@span_join (Z_U 7) 12 468 24 h_U_7_468 (@span_join (Z_U 7) 12 480 12 h_U_7_480 h_U_7_492)))))) (@span_join (Z_U 7) 252 504 242 (@span_join (Z_U 7) 120 504 132 (@span_join (Z_U 7) 60 504 60 (@span_join (Z_U 7) 24 504 36 (@span_join (Z_U 7) 12 504 12 h_U_7_504 h_U_7_516) (@span_join (Z_U 7) 12 528 24 h_U_7_528 (@span_join (Z_U 7) 12 540 12 h_U_7_540 h_U_7_552))) (@span_join (Z_U 7) 24 564 36 (@span_join (Z_U 7) 12 564 12 h_U_7_564 h_U_7_576) (@span_join (Z_U 7) 12 588 24 h_U_7_588 (@span_join (Z_U 7) 12 600 12 h_U_7_600 h_U_7_612)))) (@span_join (Z_U 7) 60 624 72 (@span_join (Z_U 7) 24 624 36 (@span_join (Z_U 7) 12 624 12 h_U_7_624 h_U_7_636) (@span_join (Z_U 7) 12 648 24 h_U_7_648 (@span_join (Z_U 7) 12 660 12 h_U_7_660 h_U_7_672))) (@span_join (Z_U 7) 36 684 36 (@span_join (Z_U 7) 12 684 24 h_U_7_684 (@span_join (Z_U 7) 12 696 12 h_U_7_696 h_U_7_708)) (@span_join (Z_U 7) 12 720 24 h_U_7_720 (@span_join (Z_U 7) 12 732 12 h_U_7_732 h_U_7_744))))) (@span_join (Z_U 7) 120 756 122 (@span_join (Z_U 7) 60 756 60 (@span_join (Z_U 7) 24 756 36 (@span_join (Z_U 7) 12 756 12 h_U_7_756 h_U_7_768) (@span_join (Z_U 7) 12 780 24 h_U_7_780 (@span_join (Z_U 7) 12 792 12 h_U_7_792 h_U_7_804))) (@span_join (Z_U 7) 24 816 36 (@span_join (Z_U 7) 12 816 12 h_U_7_816 h_U_7_828) (@span_join (Z_U 7) 12 840 24 h_U_7_840 (@span_join (Z_U 7) 12 852 12 h_U_7_852 h_U_7_864)))) (@span_join (Z_U 7) 60 876 62 (@span_join (Z_U 7) 24 876 36 (@span_join (Z_U 7) 12 876 12 h_U_7_876 h_U_7_888) (@span_join (Z_U 7) 12 900 24 h_U_7_900 (@span_join (Z_U 7) 12 912 12 h_U_7_912 h_U_7_924))) (@span_join (Z_U 7) 36 936 26 (@span_join (Z_U 7) 12 936 24 h_U_7_936 (@span_join (Z_U 7) 12 948 12 h_U_7_948 h_U_7_960)) (@span_join (Z_U 7) 12 972 14 h_U_7_972 (@span_join (Z_U 7) 12 984 2 h_U_7_984 h_U_7_996)))))))
theorem h_U_8_0 : span (Z_U 8) 12 0 = true := by decide +kernel
theorem h_U_8_12 : span (Z_U 8) 12 12 = true := by decide +kernel
theorem h_U_8_24 : span (Z_U 8) 12 24 = true := by decide +kernel
theorem h_U_8_36 : span (Z_U 8) 12 36 = true := by decide +kernel
theorem h_U_8_48 : span (Z_U 8) 3 48 = true := by decide +kernel
theorem z_U_8 : span (Z_U 8) 51 0 = true := (@span_join (Z_U 8) 24 0 27 (@span_join (Z_U 8) 12 0 12 h_U_8_0 h_U_8_12) (@span_join (Z_U 8) 12 24 15 h_U_8_24 (@span_join (Z_U 8) 12 36 3 h_U_8_36 h_U_8_48)))
theorem h_U_9_0 : span (Z_U 9) 1 0 = true := by decide +kernel
theorem z_U_9 : span (Z_U 9) 1 0 = true := h_U_9_0
theorem base_U : ∀ s : ℕ, HasCircuitSize 6 f_U s → 10 ≤ s := by
  refine prove_base 6 48 9 f_U rows_U xs_U pool_U NN_U HT_U PT_U
    ⟨pt 6 0, pt 6 28, by decide +kernel⟩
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

theorem lowerAll (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285850954191206371675597793394688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  obtain ⟨s0, hs0, q0⟩ := q70 6 (fun x : Fin 7 → Bool => (340282285850954191206371675597793394688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 0 true t
    ⟨asg 7 56, by decide +kernel⟩ ⟨asg 7 1, asg 7 57, by decide +kernel⟩ h
  have m0 := yn (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6) _ s0 q0
  have e0 : (fun x : Fin 6 → Bool => (fun x : Fin 7 → Bool => (fun x : Fin 7 → Bool => (340282285850954191206371675597793394688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (Function.update x 0 true)) (x ∘ (![0, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 6))) = (fun x : Fin 6 → Bool => (18437886961818533888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by decide +kernel
  rw [e0] at m0
  have hl := Leaf927.base_U s0 m0
  omega

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.V_meta_112702__k11

theorem PEqualNP.Outside.V_meta_112702__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285850954191206371675597793394688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282285850954191206371675597793394688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨⟨PEqualNP.Outside.V_meta_112702__k11.C, by simp [PEqualNP.Outside.V_meta_112702__k11.C, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_112702__k11.lowerAll⟩
