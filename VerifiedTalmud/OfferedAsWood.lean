import VerifiedTalmud.CatalogAdditions
/-! 106b:1–2. The flag records that it is placed on the altar as fuel. Without that intent the prohibition against burning applies. It may not be offered as a pleasing aroma but may be brought up as wood. -/
namespace Talmud.OfferedAsWood
open Catalog

def paragraph1 : List String := ["ודלמא", "כולה", "חובה", "היא", "וכל", "שהוא", "ממנו", "לאישים", "הרי", "הוא", "בבל", "תקטירו"]
def paragraph2 : List String := ["אמר", "ר'", "יהודה", "בריה", "דרבי", "שמעון", "בן", "פזי", "דמסיק", "להו", "לשום", "עצים", "וכרבי", "אליעזר", "דתניא", "רבי", "אליעזר", "אומר", "(ויקרא", "ב,", "יב)", "לריח", "ניחוח", "אי", "אתה", "מעלה", "אבל", "אתה", "מעלה", "לשום", "עצים"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayOffer (asWood : Bool) := asWood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((words.drop 14).take 6 = ["יהודה", "בריה", "דרבי", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 2 = ["וכרבי", "אליעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 4 = ["הרי", "הוא", "בבל", "תקטירו"]) ∧
    (mayOffer w = false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 5 = ["אבל", "אתה", "מעלה", "לשום", "עצים"]) ∧
    (mayOffer w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OfferedAsWood
