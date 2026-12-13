import VerifiedTalmud.Catalog

namespace Talmud.EstherEvidence
open Catalog

/- SOURCE: Megillah 7a:12–16,20.
MODELING: Distinctly model evidence about Haman’s thought and the allocation of Purim gifts. A possible ordinary explanation defeats necessity, without deciding inspiration. Two portions are modeled as exactly two slots. -/

def ordinary (critic proponent subject : Person) (inference possible : Prop) :=
  critic = «rava» ∧ proponent = Person.eliezer ∧ subject = «haman» ∧
  inference ∧ (inference → possible)

theorem alternative {i p}
    (h : ordinary «rava» Person.eliezer «haman» i p) :
    ¬ (i → ¬ p) ∧ p := by
  have e := h.2.2.2.2 h.2.2.2.1
  exact ⟨fun k => k h.2.2.2.1 e,e⟩

def allocation (reader : Person) (poor : Prop) (first second : Nat) :=
  reader = «rav-yosef-b-chiyya» ∧ (poor ↔ first ≠ second)

theorem distinction (i j : Nat) :
    allocation «rav-yosef-b-chiyya» False i j ↔ ¬ allocation «rav-yosef-b-chiyya» True i j := by
  simp [allocation]

theorem cannotCollapse (f : Nat → Nat) :
    (∀ i j, allocation «rav-yosef-b-chiyya» True i j →
      allocation «rav-yosef-b-chiyya» True (f i) (f j)) ↔
    (∀ i j, f i = f j → i = j) := by
  simp only [allocation,true_and,true_iff]
  constructor
  · intro h i j eq
    exact Classical.byContradiction fun ne => h i j ne eq
  · exact fun h i j ne eq => ne (h i j eq)

theorem noHeadcount :
    ¬ ∃ result : Prop, ∀ i j, allocation «rav-yosef-b-chiyya» True i j ↔ result := by
  rintro ⟨r,h⟩
  have a := h 0 0
  have b := h 0 1
  simp [allocation] at a b
  exact a b

end Talmud.EstherEvidence
