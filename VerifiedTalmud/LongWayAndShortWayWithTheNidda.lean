import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 18a:13. The first flag marks that he waited before withdrawing, the second that the act is otherwise the same. Abaye’s view yields a transgression on the short way only, a distinction found nowhere else for a nidda. The Hebrew spells רבה בר חנן; the only catalog entry is rava-b-hanan. The flags are as before. Only when the two acts are otherwise the same do the long and short ways differ. -/
namespace Talmud.LongWayAndShortWayWithTheNidda
open Catalog

def words : List String := ["אמר", "ליה", "רבה", "בר", "חנן", "לאביי", "אם", "כן", "מצינו", "ארוכה", "וקצרה", "בנדה"]

abbrev transgresses (waited sameAct : Bool) : Bool := !waited && sameAct

def inPassage (p : Person) : Bool :=
  if p = «rava-b-hanan» then decide ((words.drop 0).take 5 = ["אמר", "ליה", "רבה", "בר", "חנן"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava-b-hanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 4 = ["מצינו", "ארוכה", "וקצרה", "בנדה"]) ∧
    (transgresses false true = true ∧ transgresses true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava-b-hanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 2 = ["אם", "כן"]) ∧
    (transgresses w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LongWayAndShortWayWithTheNidda
