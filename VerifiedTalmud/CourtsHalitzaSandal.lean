import VerifiedTalmud.Catalog
/-! 104a:2–3. The first flag marks a sandal one may walk in, the second that it is forbidden for any other use; Ravina argues that the court’s sandal, kept only for ḥalitza, also was not made for walking. Ravina, the colleague of Rav Ashi, is Ravina I. A court messenger may walk in the court’s sandal without objection, so it is fit for walking (first flag true) and not forbidden for other use; the burial sandal is forbidden for other use and so invalid. -/
namespace Talmud.CourtsHalitzaSandal
open Catalog

def paragraph2 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "מאי", "שנא", "זקן", "העשוי", "לכבודו", "דלאו", "להילוכא", "עביד", "דבי", "דינא", "נמי", "לאו", "להילוכא", "עביד"]
def paragraph3 : List String := ["א\"ל", "אילו", "מסגי", "ביה", "שלוחא", "דבי", "דינא", "מי", "קפיד", "עליה", "דיינא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev validForHalitza (fitForWalking forbiddenForOtherUse : Bool) := fitForWalking && !forbiddenForOtherUse

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["א\"ל", "רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 6 = ["דבי", "דינא", "נמי", "לאו", "להילוכא", "עביד"]) ∧
    (validForHalitza false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 8 = ["אילו", "מסגי", "ביה", "שלוחא", "דבי", "דינא", "מי", "קפיד"]) ∧
    (validForHalitza true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CourtsHalitzaSandal
