import VerifiedTalmud.Catalog
/-! 86a:9. The first flag records delayed payment to the butcher. The second marks a place where payment is collected, in Abaye’s qualification. Abaye limits Rav’s example to places without collection. -/
namespace Talmud.DelayedPaymentDesecration
open Catalog

def words : List String := ["היכי", "דמי", "חילול", "השם", "אמר", "רב", "כגון", "אנא", "אי", "שקילנא", "בישרא", "מטבחא", "ולא", "יהיבנא", "דמי", "לאלתר", "אמר", "אביי", "לא", "שנו", "אלא", "באתרא", "דלא", "תבעי", "אבל", "באתרא", "דתבעי", "לית", "לן", "בה"]

abbrev desecration (delays claimed : Bool) := delays && !claimed

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["אמר", "רב", "כגון"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 4 = ["ולא", "יהיבנא", "דמי", "לאלתר"]) ∧
    (desecration d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 6 = ["אבל", "באתרא", "דתבעי", "לית", "לן", "בה"]) ∧
    (desecration d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DelayedPaymentDesecration
