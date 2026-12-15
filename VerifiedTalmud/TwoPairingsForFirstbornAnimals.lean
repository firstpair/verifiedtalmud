import VerifiedTalmud.Catalog
/-! 26b:10–12. Follow Rav Kahana’s comparison with firstborn sons for sheep and first fruits for oxen. The numbered Kahana identity remains open. Compare the alternative raised in the objection without deciding the eventual resolution. -/
namespace Talmud.TwoPairingsForFirstbornAnimals
open Catalog

def paragraph10 : List String := ["גמ׳", "מנה\"מ", "אמר", "רב", "כהנא", "דאמר", "קרא", "(שמות", "כב,", "כח)", "בכור", "בניך", "תתן", "לי", "כן", "תעשה", "לצאנך"]
def paragraph11 : List String := ["מלאתך", "ודמעך", "לא", "תאחר", "כן", "תעשה", "לשורך"]
def paragraph12 : List String := ["איפוך", "אנא", "מסתברא", "דמקדם", "למקדם", "דמאחר", "לדמאחר", "אדרבה", "דסמיך", "ליה", "לדסמיך", "ליה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev days (reverse ox : Bool) : Nat := if ox != reverse then 50 else 30

theorem textualCase  :
    ((words.drop 10).take 7 = ["בכור", "בניך", "תתן", "לי", "כן", "תעשה", "לצאנך"] ∧
     (words.drop 17).take 7 = ["מלאתך", "ודמעך", "לא", "תאחר", "כן", "תעשה", "לשורך"]) ∧
    (days false false = 30 ∧ days false true = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (ox : Bool) :
    ((words.drop 24).take 2 = ["איפוך", "אנא"] ∧
     (words.drop 27).take 4 = ["דמקדם", "למקדם", "דמאחר", "לדמאחר"]) ∧
    (days false ox ≠ days true ox) := by
  refine ⟨by decide, ?_⟩
  cases ox <;> decide

end Talmud.TwoPairingsForFirstbornAnimals
