import VerifiedTalmud.Catalog

/-! Shabbat 55b:12–19. Distinguish performing the particular act
alleged, delaying offerings, and failure to protest. These arguments
are alternative readings, not cumulative assertions of historical fact. -/
namespace Talmud.EliSons
open Catalog

def ravPremise (speaker : Person) (act serving : Person → Prop) :=
  speaker = «rav» ∧ serving «pinchas-(son-of-eli)» ∧
    (act «pinchas-(son-of-eli)» → ¬ serving «pinchas-(son-of-eli)»)

def paired (speaker : Person) (act : Person → Prop) :=
  speaker = «rabbi-yonatan» ∧ (act «hofni» ↔ act «pinchas-(son-of-eli)»)

theorem descendant (a s : Person → Prop) (h : ravPremise «rav» a s) :
    ¬ a «pinchas-(son-of-eli)» :=
  fun q => h.2.2 q h.2.1

theorem extension (a s : Person → Prop) (h : ravPremise «rav» a s)
    (j : paired «rabbi-yonatan» a) :
    ¬ a «hofni» ∧ ¬ a «pinchas-(son-of-eli)» := by
  exact ⟨fun x => descendant a s h (j.2.mp x), descendant a s h⟩

theorem independent :
    ∃ a s, ravPremise «rav» a s ∧ a «hofni» ∧ ¬ paired «rabbi-yonatan» a := by
  refine ⟨(· = «hofni»),fun _ => True,?_,rfl,?_⟩
  · exact ⟨rfl,trivial,fun x => False.elim ((by decide : «pinchas-(son-of-eli)» ≠ «hofni») x)⟩
  · exact fun h => (by decide : «pinchas-(son-of-eli)» ≠ «hofni») (h.2.mp rfl)

inductive Ground where | delay | silence
open Ground
def blamed (why : Ground) (a : Person → Prop) (delayed duty objected : Prop) (p : Person) :=
  a p ∨ match why with
  | delay => delayed
  | silence => p = «pinchas-(son-of-eli)» ∧ a «hofni» ∧ duty ∧ ¬ objected

def both (why : Ground) (a : Person → Prop) (d u o : Prop) :=
  blamed why a d u o «hofni» ∧ blamed why a d u o «pinchas-(son-of-eli)»

theorem delayed_offerings (a s : Person → Prop) (h : ravPremise «rav» a s)
    (j : paired «rabbi-yonatan» a) (d u o : Prop) :
    both delay a d u o ↔ d := by
  obtain ⟨x,y⟩ := extension a s h j
  simp [both,blamed,x,y]

theorem protest (a s : Person → Prop) (h : ravPremise «rav» a s) (d u o : Prop) :
    both silence a d u o ↔ a «hofni» ∧ u ∧ ¬ o := by
  simp only [both,blamed,descendant _ _ h]
  grind

theorem tension (a s : Person → Prop) (h : ravPremise «rav» a s)
    (j : paired «rabbi-yonatan» a) (d u o : Prop) :
    ¬ both silence a d u o := by
  intro claim
  exact (extension _ _ h j).1 ((protest _ _ h _ _ _).mp claim).1

theorem sole_actor (a s : Person → Prop) (h : ravPremise «rav» a s) (d u o : Prop)
    (claim : both silence a d u o) (p : Person)
    (son : p = «hofni» ∨ p = «pinchas-(son-of-eli)») : a p ↔ p = «hofni» := by
  have x := (protest _ _ h _ _ _).mp claim
  rcases son with rfl|rfl
  · simp [x.1]
  · simp [descendant _ _ h,show «pinchas-(son-of-eli)» ≠ «hofni» by decide]

theorem shared_blame :
    ∃ a b s, ravPremise «rav» a s ∧ ravPremise «rav» b s ∧
      paired «rabbi-yonatan» a ∧ both delay a True False False ∧
      both silence b False True False ∧ ¬ a «hofni» ∧ b «hofni» := by
  obtain ⟨b,s,hb,hf,_⟩ := independent
  let a : Person → Prop := fun _ => False
  have ha : ravPremise «rav» a s := ⟨rfl,hb.2.1,False.elim⟩
  have h : paired «rabbi-yonatan» a := ⟨rfl,Iff.rfl⟩
  exact ⟨a,b,s,ha,hb,h,(delayed_offerings _ _ ha h _ _ _).mpr trivial,
    (protest _ _ hb _ _ _).mpr ⟨hf,trivial,id⟩,id,hf⟩

end Talmud.EliSons
