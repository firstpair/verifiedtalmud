import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49b:1. Ravina connects Numbers 28:7 and Exodus 29:34 through the shared term for sanctity. The second verse supplies the rule about burning leftovers. The passage supplies no patronymic for Ravina. The question asks where burning enters. Even accepting the verbal link, removing the rule about leftovers removes this route to the conclusion. -/
namespace Talmud.TheSharedWordForSanctity
open Catalog

def words : List String := ["כשם", "שניסוכו", "בקדושה", "כך", "שריפתו", "בקדושה", "מאי", "משמע", "אמר", "רבינא", "אתיא", "קדש", "קדש", "כתיב", "הכא", "(במדבר", "כח,", "ז)", "בקדש", "הסך", "נסך", "וכתיב", "התם", "(שמות", "כט,", "לד)", "ושרפת", "את", "הנותר", "באש", "לא", "יאכל", "כי", "קדש", "הוא"]

abbrev transfer1742 (leftoverRule analogy : Bool) := leftoverRule && analogy

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 9).take 1 = ["רבינא"]) else
  false

theorem textualCase (rule a : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 8).take 5 = ["אמר", "רבינא", "אתיא", "קדש", "קדש"] ∧
     (words.drop 18).take 3 = ["בקדש", "הסך", "נסך"] ∧
     (words.drop 32).take 3 = ["כי", "קדש", "הוא"]) ∧
    (transfer1742 rule a = true ↔ rule = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases rule <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 0).take 6 = ["כשם", "שניסוכו", "בקדושה", "כך", "שריפתו", "בקדושה"] ∧
     (words.drop 26).take 4 = ["ושרפת", "את", "הנותר", "באש"]) ∧
    (transfer1742 false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheSharedWordForSanctity
