import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 115b:2–5. Once for each dipping: two washings for two dippings. Reciting the Haggada and Hallel may distract him so that he touches something; without distraction one washing would do. -/
namespace Talmud.TwoDippingsTwoWashings
open Catalog

def paragraph2 : List String := ["ואמר", "רב", "פפא", "לא", "נישהי", "איניש", "מרור", "בחרוסת", "דילמא", "אגב", "חלייה", "דתבלין", "מבטיל", "ליה", "למרוריה", "ובעינן", "טעם", "מרור", "וליכא", "אדבריה", "רב", "חסדא", "לרבנא", "עוקבא", "ודרש", "נטל", "ידיו", "בטיבול", "ראשון", "נוטל", "ידיו", "בטיבול", "שני"]
def paragraph3 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "פפא", "הא", "בעלמא", "איתמר", "דאי", "סלקא", "דעתך", "הכא", "איתמר", "למה", "לי", "נטילת", "ידים", "תרי", "זימני", "הא", "משא", "ליה", "ידיה", "חדא", "זימנא"]
def paragraph4 : List String := ["אמר", "להו", "רב", "פפא", "אדרבה", "הכא", "איתמר", "דאי", "ס\"ד", "בעלמא", "איתמר", "למה", "לי", "תרי", "טיבולי"]
def paragraph5 : List String := ["אלא", "מאי", "הכא", "איתמר", "נטילת", "ידים", "תרי", "זימני", "למה", "לי", "הא", "משא", "ליה", "ידיה", "חדא", "זימנא", "אמרי", "כיון", "דבעי", "למימר", "אגדתא", "והלילא", "דילמא", "אסוחי", "אסחיה", "לדעתיה", "ונגע"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev washes (firstDip secondDip : Bool) : Nat := (if firstDip then 1 else 0) + (if secondDip then 1 else 0)
abbrev washesNeeded (distracted : Bool) : Nat := if distracted then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["ואמר", "רב", "פפא"]) else
  if p = «rav-chisda» then decide ((words.drop 20).take 2 = ["רב", "חסדא"]) else
  if p = «rabbana-ukva» then decide ((words.drop 22).take 2 = ["לרבנא", "עוקבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbana-ukva» = true ∧
     (words.drop 25).take 8 = ["נטל", "ידיו", "בטיבול", "ראשון", "נוטל", "ידיו", "בטיבול", "שני"]) ∧
    (washes true true = 2 ∧ washes true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbana-ukva» = true ∧
     (words.drop 95).take 5 = ["דילמא", "אסוחי", "אסחיה", "לדעתיה", "ונגע"]) ∧
    (washesNeeded true = 2 ∧ washesNeeded false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDippingsTwoWashings
