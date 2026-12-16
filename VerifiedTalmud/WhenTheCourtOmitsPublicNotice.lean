import VerifiedTalmud.Catalog
/-! 100b:6. Assume a sale for which notice is required. The earlier source alone might address only an agent’s failure to announce. The court’s omission counts as error under the same condition as the agent’s omission. -/
namespace Talmud.WhenTheCourtOmitsPublicNotice
open Catalog

def words : List String := ["אי", "מההיא", "הוה", "אמינא", "ה\"מ", "שליח", "אבל", "ב\"ד", "לא", "קמ\"ל"]

abbrev error351 (court extension omitted : Bool) := omitted && (!court || extension)

theorem textualCase (c : Bool) :
    ((words.drop 0).take 9 = ["אי", "מההיא", "הוה", "אמינא", "ה\"מ", "שליח", "אבל", "ב\"ד", "לא"]) ∧
    (error351 c false true = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    ((words.drop 6).take 4 = ["אבל", "ב\"ד", "לא", "קמ\"ל"]) ∧
    (error351 true true m = error351 false true m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WhenTheCourtOmitsPublicNotice
