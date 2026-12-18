import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 3a:6–7,10–11 and 3b:2–8.
MODEL: Distinct alternative readings of a dispute, followed by a different
question about assent. Count a majority strictly, with fixed denominators.
Only the numerical tests for liability are represented.
-/

namespace Talmud.CourtMajority
open Catalog

/-- Rav Pappa's suggested distinction. Keep the electorate fixed and vary
    only whether participating judges are included in the numerator. -/
def publicTest (interpreter : Person) (includeCourt : Bool)
    (lay judges population : Nat) : Prop :=
  interpreter = «rav-pappa» ∧ 2 * (lay + if includeCourt then judges else 0) > population

def attribution7 : List String := ["ואמר", "רב", "אדא", "בר", "אבא", "מאי", "קרא", "(מלאכי", "ג,", "ט)", "במארה", "אתם", "נארים", "ואותי", "אתם", "קובעים", "הגוי", "כולו", "והא", "הכא", "דכתי'", "הגוי", "כולו", "ורובא", "ככולא", "דמי", "תיובתא", "דר'", "(יוחנן)", "[יונתן]", "תיובתא"]

def participant (p : Person) : Bool :=
  if p = «malachi» then decide ((attribution7.drop 7).take 1 = ["(מלאכי"]) else
  if p = «rabbi-yonatan» then decide ((attribution7.drop 29).take 1 = ["[יונתן]"]) else
  false

theorem criticalRange (lay judges total : Nat) :
    (publicTest «rav-pappa» true lay judges total ∧
    ¬ publicTest «rav-pappa» false lay judges total) ↔
    lay ≤ total / 2 ∧ total / 2 + 1 - lay ≤ judges := by
  simp [publicTest]
  omega

theorem minimumJudges (lay total : Nat) (h : 2 * lay ≤ total) :
    let required := total / 2 + 1 - lay
    publicTest «rav-pappa» true lay required total ∧
    ¬ publicTest «rav-pappa» true lay (required - 1) total := by
  simp [publicTest]
  omega

/-- Only the two tribe counts expressly tested by the baraita. -/
def tribalCase (reporter : Person) (tribes participants total : Nat) : Prop :=
  reporter = «rabbi-shimon-b-elazar» ∧
  ((tribes = 6 ∧ 2 * participants > total) ∨ tribes = 7)

theorem crossingSix (n total : Nat) :
    (tribalCase «rabbi-shimon-b-elazar» 7 n total ∧
    ¬ tribalCase «rabbi-shimon-b-elazar» 6 n total) ↔ 2 * n ≤ total := by
  simp [tribalCase]

theorem twoMajorities :
    tribalCase «rabbi-shimon-b-elazar» 6 61 120 ∧ 2 * 6 ≤ 12 ∧
    tribalCase «rabbi-shimon-b-elazar» 7 59 120 ∧ 2 * 59 ≤ 120 := by
  unfold tribalCase
  decide

/-- Rabbi Yonatan's initial reading. Compare the final reading separately. -/
def unanimous (teacher : Person) (size present voices nods : Nat) : Prop :=
  teacher = «rabbi-yonatan» ∧ present = size ∧ voices + nods = size

def fullCourt (size present voices nods : Nat) : Prop :=
  present = size ∧ 2 * (voices + nods) > size

theorem disputedVotes (size present voices nods : Nat) (h : voices + nods ≤ present) :
    (fullCourt size present voices nods ∧
     ¬ unanimous «rabbi-yonatan» size present voices nods) ↔
    present = size ∧ size / 2 < voices + nods ∧ voices + nods < size := by
  simp only [fullCourt, unanimous, true_and]
  omega

theorem lastNod (size : Nat) (h : 2 < size) :
    unanimous «rabbi-yonatan» size size (size - 1) 1 ∧
    ¬ unanimous «rabbi-yonatan» size size (size - 1) 0 ∧
    fullCourt size size (size - 1) 0 ∧ ¬ fullCourt size (size - 1) (size - 1) 0 := by
  simp only [unanimous, true_and, fullCourt]
  omega

/-- Rav Mesharshiyya's objection uses the majority reading of “entire”
    supported by Rav Adda's citation. This is a necessary capacity test. -/
def decreeTest (objector expositor : Person) (able total : Nat) : Prop :=
  objector = «rav-mesharshiya» ∧ expositor = «rav-adda-b-abba» ∧ 2 * able > total

theorem countermodelRange (n : Nat) :
    (participant «malachi» = true ∧
     participant «rabbi-yonatan» = true) ∧
    ((∃ k, k < n ∧ decreeTest «rav-mesharshiya» «rav-adda-b-abba» k n) ↔ n ≥ 3) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨k, hk, h⟩
    unfold decreeTest at h
    omega
  · intro h
    exact ⟨n - 1, by omega, rfl, rfl, by omega⟩

theorem hundredJudges (k : Nat) (h : k ≤ 100) :
    (decreeTest «rav-mesharshiya» «rav-adda-b-abba» k 100 ∧
    ¬ unanimous «rabbi-yonatan» 100 100 k 0) ↔ 51 ≤ k ∧ k ≤ 99 := by
  simp only [unanimous, decreeTest, true_and]
  omega

theorem presenceRequired (total present yes : Nat) :
    fullCourt total present yes 0 ↔
    present = total ∧ decreeTest «rav-mesharshiya» «rav-adda-b-abba» yes total := by
  simp [decreeTest, fullCourt]

end Talmud.CourtMajority
