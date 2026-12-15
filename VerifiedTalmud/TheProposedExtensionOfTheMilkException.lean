import VerifiedTalmud.Catalog
/-! 6b:8. Permission for milk from a kosher animal is the initial novelty under both readings. Extending the exception would permit milk of a nonkosher animal. The teaching rejects this extension. -/
namespace Talmud.TheProposedExtensionOfTheMilkException
open Catalog

def words : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "דבהמה", "טהורה", "נמי", "חידוש", "הוא", "דאמר", "מר", "דם", "נעכר", "ונעשה", "חלב", "וכיון", "דחידוש", "הוא", "בבהמה", "טמאה", "נמי", "לישתרי", "קמ\"ל"]

abbrev permitted (kosher extendException : Bool) := kosher || extendException

theorem textualCase (e : Bool) :
    ((words.drop 4).take 6 = ["הואיל", "דבהמה", "טהורה", "נמי", "חידוש", "הוא"]) ∧
    (permitted true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 19).take 5 = ["בבהמה", "טמאה", "נמי", "לישתרי", "קמ\"ל"]) ∧
    (permitted false e = e ∧ permitted false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheProposedExtensionOfTheMilkException
