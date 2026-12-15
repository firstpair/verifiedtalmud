import VerifiedTalmud.Catalog
/-! 155b:12. The first flag marks a gift rather than a sale, the second Rav Ashi’s objection. On Ameimar’s view his sale is void but his gift stands. On Rav Ashi’s view the sale is void although the seller receives money, so a gift, for which he receives nothing, is void all the more. -/
namespace Talmud.GiftByTheUnderageHeir
open Catalog

def words : List String := ["אמר", "אמימר", "ומתנתו", "מתנה", "א\"ל", "רב", "אשי", "לאמימר", "השתא", "ומה", "זביני", "דמקבל", "זוזי", "אמרת", "דלא", "דלמא", "מוזיל", "ומזבין", "כל", "שכן", "מתנה", "דלא", "מטי", "ליה", "ולא", "מידי", "א\"ל"]

abbrev transferValid (isGift ashiView : Bool) : Bool := isGift && !ashiView

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 5).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 2 = ["ומתנתו", "מתנה"]) ∧
    (transferValid g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 3 = ["כל", "שכן", "מתנה"]) ∧
    (transferValid g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.GiftByTheUnderageHeir
