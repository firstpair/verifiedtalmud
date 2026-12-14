import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100a:12. Rabbi Yehuda son of Rabbi Shimon ben Pazi relies on the baraita of Rabbi Elazar (whose identity among the Tannaim of that name is not modeled). The first flag marks burning as a pleasing aroma, the second burning as wood. It may be brought up as wood, so it is placed on the altar without being offered as a sacrifice. -/
namespace Talmud.FirstbornOfferedAsWood
open Catalog

def words : List String := ["א\"ר", "יהודה", "בריה", "דרבי", "שמעון", "בן", "פזי", "דמסיק", "להו", "לשום", "עצים", "כר'", "אלעזר", "דתניא", "רבי", "אלעזר", "אומר", "לריח", "ניחוח", "אי", "אתה", "מעלה", "אבל", "אתה", "מעלה", "לשום", "עצים"]

abbrev mayOffer (asFragrance asWood : Bool) := !asFragrance && asWood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» then decide ((words.drop 1).take 6 = ["יהודה", "בריה", "דרבי", "שמעון", "בן", "פזי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     (words.drop 17).take 5 = ["לריח", "ניחוח", "אי", "אתה", "מעלה"]) ∧
    (mayOffer true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f w : Bool) :
    (inPassage «rabbi-yehuda-son-of-rabbi-shimon-b-pazi» = true ∧
     (words.drop 22).take 5 = ["אבל", "אתה", "מעלה", "לשום", "עצים"]) ∧
    (mayOffer false true = true ∧ (mayOffer f w = true ↔ (f = false ∧ w = true))) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.FirstbornOfferedAsWood
