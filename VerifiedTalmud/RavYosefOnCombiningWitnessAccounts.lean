import VerifiedTalmud.Catalog
/-! 25a:13. Assume all other qualifications in Rav Yosef’s objection and vary the presence of another witness. Apply the objection’s disqualification only to the willing account. Leave the marriage question open. -/
namespace Talmud.RavYosefOnCombiningWitnessAccounts
open Catalog

def words : List String := ["והאמר", "רב", "יוסף", "פלוני", "רבעני", "לאונסי", "הוא", "ואחר", "מצטרפין", "להרגו", "לרצוני", "רשע", "הוא", "והתורה", "אמרה", "(שמות", "כג,", "א)", "אל", "תשת", "ידך", "עם", "רשע", "להיות", "עד", "חמס"]

abbrev sourceTeacher := «rav-yosef-b-chiyya»
abbrev pairAvailable (willing other : Bool) := !willing && other

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 5 = ["לאונסי", "הוא", "ואחר", "מצטרפין", "להרגו"]) ∧
    (sourceTeacher = «rav-yosef-b-chiyya» ∧ pairAvailable false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 3 = ["לרצוני", "רשע", "הוא"] ∧
     (words.drop 18).take 8 = ["אל", "תשת", "ידך", "עם", "רשע", "להיות", "עד", "חמס"]) ∧
    (pairAvailable true o ≠ pairAvailable false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavYosefOnCombiningWitnessAccounts
