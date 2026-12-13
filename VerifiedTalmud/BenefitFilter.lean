import VerifiedTalmud.Catalog

namespace Talmud.BenefitFilter
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:12:10.
MODELING: Treat Yose son of Abun’s explanation as a necessary filter on the list. Add the response about extirpation as a second filter, without assigning that anonymous reply to Yose. No claim that passing both guarantees listing. -/

def fits (p : Person) (listed benefitBan : Prop) :=
  p = «rebbi-yose-b-rebbu-abun» ∧ (listed → benefitBan)
def compatible (p : Person) (listed ban severe : Prop) :=
  fits p listed ban ∧ (listed → ¬severe)

theorem extraExclusion (l b k : Prop) :
    (fits «rebbi-yose-b-rebbu-abun» l b ∧ ¬compatible «rebbi-yose-b-rebbu-abun» l b k)
    ↔ l ∧ b ∧ k := by
  unfold compatible fits
  grind

theorem forcedAbsence (b k : Prop) :
    (∀ l, compatible «rebbi-yose-b-rebbu-abun» l b k → ¬l) ↔ ¬b ∨ k := by
  constructor
  · intro h
    have := h True
    unfold compatible fits at this
    grind
  · unfold compatible fits
    grind

theorem notSufficient :
    ¬∃ classify : Prop → Prop → Prop, ∀ l b k,
       compatible «rebbi-yose-b-rebbu-abun» l b k → (classify b k ↔ l) := by
  rintro ⟨f,h⟩
  have a := h True True False
  have b := h False True False
  simp [compatible,fits] at a b
  contradiction

end Talmud.BenefitFilter
