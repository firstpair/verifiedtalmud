import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 62b:4–5. The first flag marks an agent of receipt appointed by the wife; the second marks the view that "deliver" works like "acquire". Then only the wife’s appointment makes the handover final. -/
namespace Talmud.ReceiveOrDeliver
open Catalog

def paragraph4 : List String := ["גמ׳", "א\"ל", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "טעמא", "דלא", "שויתיה", "איהי", "שליח", "לקבלה", "הא", "שויתיה", "איהי", "שליח", "לקבלה", "רצה", "לחזור", "לא", "יחזור", "ש\"מ", "הולך", "כזכי", "דמי"]
def paragraph5 : List String := ["לא", "לעולם", "אימא", "לך", "הולך", "לאו", "כזכי", "דמי", "והתקבל", "גט", "לאשתי", "איצטריכא", "ליה"]

def words : List String := paragraph4 ++ paragraph5
abbrev finalOnHandover (wifeAppointed deliverIsAcquire : Bool) := wifeAppointed || deliverIsAcquire

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-avya» then decide ((words.drop 3).take 4 = ["אחא", "בריה", "דרב", "אויא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 9 = ["הא", "שויתיה", "איהי", "שליח", "לקבלה", "רצה", "לחזור", "לא", "יחזור"]) ∧
    (finalOnHandover true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 32).take 4 = ["הולך", "לאו", "כזכי", "דמי"]) ∧
    (finalOnHandover w false = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ReceiveOrDeliver
