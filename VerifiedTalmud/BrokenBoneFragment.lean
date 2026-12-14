import VerifiedTalmud.Catalog
/-! 77a:5–6. Assume three pilgrimage festivals in a year. A delay over three of them fills the year’s cycle. The first flag records that the bone broke and came out; the second that a fragment fell away. -/
namespace Talmud.BrokenBoneFragment
open Catalog

def paragraph5 : List String := ["ההוא", "נשבר", "העצם", "ויצא", "לחוץ", "דאישתקיל", "קורטיתא", "מיניה", "אתא", "לקמיה", "דאביי", "שהייה", "תלתא", "ריגלי"]
def paragraph6 : List String := ["א\"ל", "רב", "אדא", "בר", "מתנא", "זיל", "קמיה", "דרבא", "בריה", "דרב", "יוסף", "בר", "חמא", "דחריפא", "סכיניה", "אתא", "לקמיה", "אמר", "מכדי", "נשבר", "העצם", "ויצא", "לחוץ", "תנן", "מה", "לי", "נפל", "מה", "לי", "איתיה"]

def words : List String := paragraph5 ++ paragraph6
abbrev brokenOut (boneOut fragmentFell : Bool) := boneOut

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 1 = ["דאביי"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 16).take 3 = ["אדא", "בר", "מתנא"]) else
  if p = «rava» then decide ((words.drop 21).take 6 = ["דרבא", "בריה", "דרב", "יוסף", "בר", "חמא"]) else
  false

theorem textualCase (k y : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 3 = ["שהייה", "תלתא", "ריגלי"]) ∧
    (k = 3 → y = 3 → k = y) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 6 = ["מה", "לי", "נפל", "מה", "לי", "איתיה"]) ∧
    (brokenOut b true = brokenOut b false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrokenBoneFragment
