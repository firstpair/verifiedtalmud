import VerifiedTalmud.Catalog
/-! 86b:17. The first field tracks the stated rationale of preventing desecration of the Name when the apparent example misleads others. With a signed decree the second field tracks whether the punishment proceeds under the stated contrast. Repentance holds it back. -/
namespace Talmud.ExposureAndTheSignedDecree
open Catalog

def words : List String := ["מפרסמין", "את", "החנפין", "מפני", "חילול", "השם", "שנאמר", "(יחזקאל", "ג,", "כ)", "ובשוב", "צדיק", "מצדקו", "ועשה", "עול", "ונתתי", "מכשול", "לפניו", "תשובת", "המוחלטין", "מעכבת", "הפורענות", "ואע\"פ", "שנחתם", "עליו", "גזר", "דין", "של", "פורענות"]

abbrev claims495 (hypocrisy danger signedDecree repentance : Bool) := (hypocrisy && danger, signedDecree && !repentance)

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 7).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (d s r : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 0).take 6 = ["מפרסמין", "את", "החנפין", "מפני", "חילול", "השם"] ∧
     (words.drop 10).take 8 = ["ובשוב", "צדיק", "מצדקו", "ועשה", "עול", "ונתתי", "מכשול", "לפניו"]) ∧
    ((claims495 true d s r).1 = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> cases r <;> decide

theorem consequence (h d r : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 18).take 4 = ["תשובת", "המוחלטין", "מעכבת", "הפורענות"] ∧
     (words.drop 22).take 7 = ["ואע\"פ", "שנחתם", "עליו", "גזר", "דין", "של", "פורענות"]) ∧
    ((claims495 h d true r).2 = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> cases r <;> decide

end Talmud.ExposureAndTheSignedDecree
