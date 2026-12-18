import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 68a:8. Track two features separately. The first is the pair of commands to leave and refrain from entry. The second is a distinct camp. Ravina proposes that the commands suffice. The passage leaves his numbered identity open. The reply observes that the shorter wording could still express both commands. It requires a distinct referent for the repeated noun. -/
namespace Talmud.RavinaAndTheRepeatedWordCamp
open Catalog

def words : List String := ["מתקיף", "לה", "רבינא", "אימא", "אידי", "ואידי", "למחנה", "שכינה", "ולעבור", "עליו", "בעשה", "ולא", "תעשה", "אם", "כן", "לימא", "קרא", "ויצא", "אל", "מחוץ", "למחנה", "ולא", "יבא", "אל", "תוך", "המחנה", "למה", "לי", "שמע", "מינה", "ליתן", "לו", "מחנה", "אחרת:"]

abbrev account1533 (twoCommands secondCamp : Bool) := (twoCommands, secondCamp)

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 3).take 5 = ["אימא", "אידי", "ואידי", "למחנה", "שכינה"] ∧
     (words.drop 10).take 3 = ["בעשה", "ולא", "תעשה"]) ∧
    ((account1533 true s).1 = true ∧ ((account1533 true s).2 = false ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c s : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 13).take 12 = ["אם", "כן", "לימא", "קרא", "ויצא", "אל", "מחוץ", "למחנה", "ולא", "יבא", "אל", "תוך"] ∧
     (words.drop 25).take 9 = ["המחנה", "למה", "לי", "שמע", "מינה", "ליתן", "לו", "מחנה", "אחרת:"]) ∧
    (account1533 c s = (true,true) ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.RavinaAndTheRepeatedWordCamp
