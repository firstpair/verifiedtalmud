import VerifiedTalmud.Catalog
/-! 42b:7–8. Rabba explains Rav Ḥisda: a hen usually lays on a rubbish heap, not on a slope, so the rescue is uncommon and the Sages did not permit it. The flags mark a vessel placed for rescue and a common case. Abaye objected from it; it speaks of new jars that commonly burst, so that rescue is common and permitted. -/
namespace Talmud.VesselBeneathTheHen
open Catalog

def paragraph7 : List String := ["גמ׳", "אמר", "רב", "חסדא", "אע\"פ", "שאמרו", "אין", "נותנין", "כלי", "תחת", "תרנגולת", "לקבל", "ביצתה", "אבל", "כופה", "עליה", "כלי", "שלא", "תשבר", "אמר", "רבה", "מ\"ט", "דרב", "חסדא", "קסבר", "תרנגולת", "עשויה", "להטיל", "ביצתה", "באשפה", "ואינה", "עשויה", "להטיל", "ביצתה", "במקום", "מדרון", "והצלה", "מצויה", "התירו", "והצלה", "שאינה", "מצויה", "לא", "התירו"]
def paragraph8 : List String := ["איתיבי", "אביי", "והצלה", "שאינה", "מצויה", "לא", "התירו", "והתניא", "נשברה", "לו", "חבית", "של", "טבל", "בראש", "גגו", "מביא", "כלי", "ומניח", "תחתיה", "בגולפי", "חדתי", "דשכיחי", "דפקעי"]

def words : List String := paragraph7 ++ paragraph8
abbrev placeVessel (forRescue common : Bool) : Bool := forRescue && common

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 19).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((words.drop 44).take 2 = ["איתיבי", "אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 6 = ["ואינה", "עשויה", "להטיל", "ביצתה", "במקום", "מדרון"]) ∧
    (placeVessel true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 63).take 4 = ["בגולפי", "חדתי", "דשכיחי", "דפקעי"]) ∧
    (placeVessel r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.VesselBeneathTheHen
