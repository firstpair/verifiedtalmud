import VerifiedTalmud.Catalog
/-! 27a:16. The flags mark that the item is a Torah scroll and that the seller is starving. A Torah scroll may not be sold. Same flags. Rabban Shimon ben Gamliel (of the baraita, taken as rabban-shimon-b-gamliel-(ii)) says even one with nothing to eat may not; hunger changes nothing. -/
namespace Talmud.NeverSellATorahScroll
open Catalog

def words : List String := ["ת\"ר", "לא", "ימכור", "אדם", "ס\"ת", "אע\"פ", "שאינו", "צריך", "לו", "יתר", "על", "כן", "ארשב\"ג", "אפי'", "אין", "לו", "מה", "יאכל", "ומכר", "ס\"ת", "או", "בתו", "אינו", "רואה", "סימן", "ברכה", "לעולם:"]

abbrev permittedSale (torahScroll starving : Bool) : Bool := !torahScroll || (starving && !torahScroll)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 12).take 1 = ["ארשב\"ג"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 3 = ["לא", "ימכור", "אדם"]) ∧
    (permittedSale t false = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 5 = ["אין", "לו", "מה", "יאכל", "ומכר"]) ∧
    (permittedSale true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NeverSellATorahScroll
