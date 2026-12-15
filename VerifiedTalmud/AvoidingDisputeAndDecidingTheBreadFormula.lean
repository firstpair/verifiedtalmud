import VerifiedTalmud.Catalog
/-! 38b:1–2. Track the presence of the definite article. The speaker avoided the point of disagreement by saying motzi. Selection here means matching the wording of the explicit ruling. The ruling chooses hamotzi on their past sense of the verb. This does not assess the validity of other blessings. -/
namespace Talmud.AvoidingDisputeAndDecidingTheBreadFormula
open Catalog

def paragraph1 : List String := ["אשמעינן", "טעמא", "ואשמעינן", "דהלכתא", "כרבנן", "אלא", "דאמר", "מוציא", "מאי", "קמ\"ל", "ואיהו", "דעבד", "לאפוקי", "נפשיה", "מפלוגתא"]
def paragraph2 : List String := ["והלכתא", "המוציא", "לחם", "מן", "הארץ", "דקי\"ל", "כרבנן", "דאמרי", "דאפיק", "משמע:"]

def words : List String := paragraph1 ++ paragraph2
abbrev agreement78 (article : Bool) := !article
abbrev selected78 (article : Bool) := article

theorem textualCase (a : Bool) :
    ((words.drop 5).take 5 = ["אלא", "דאמר", "מוציא", "מאי", "קמ\"ל"] ∧
     (words.drop 10).take 5 = ["ואיהו", "דעבד", "לאפוקי", "נפשיה", "מפלוגתא"]) ∧
    (agreement78 a = true → selected78 a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 5 = ["והלכתא", "המוציא", "לחם", "מן", "הארץ"] ∧
     (words.drop 20).take 5 = ["דקי\"ל", "כרבנן", "דאמרי", "דאפיק", "משמע:"]) ∧
    (selected78 a = true ∧ agreement78 a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AvoidingDisputeAndDecidingTheBreadFormula
