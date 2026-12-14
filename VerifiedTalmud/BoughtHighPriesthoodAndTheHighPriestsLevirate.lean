import VerifiedTalmud.Catalog
/-! 61a:8–9. Martha daughter of Boethus gave King Yannai a measure of dinars for the appointment; the second flag marks the bought favor. He may not marry a widow, so he performs ḥalitza; the second flag marks that the yevama is his brother’s widow. -/
namespace Talmud.BoughtHighPriesthoodAndTheHighPriestsLevirate
open Catalog

def paragraph8 : List String := ["מעשה", "ביהושע", "וכו':", "מנהו", "אין", "נתמנה", "לא", "אמר", "רב", "יוסף", "קטיר", "קחזינא", "הכא", "דאמר", "רב", "אסי", "תרקבא", "דדינרי", "עיילה", "ליה", "מרתא", "בת", "ביתוס", "לינאי", "מלכא", "עד", "דמוקי", "ליה", "ליהושע", "בן", "גמלא", "בכהני", "רברבי:"]
def paragraph9 : List String := ["מתני׳", "כהן", "גדול", "שמת", "אחיו", "חולץ", "ולא", "מייבם:"]

def words : List String := paragraph8 ++ paragraph9
abbrev appointedProperly (appointed boughtFavor : Bool) := appointed && !boughtFavor
abbrev mayLevirate (highPriest widowOfBrother : Bool) := !(highPriest && widowOfBrother)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 4 = ["אמר", "רב", "יוסף", "קטיר"]) else
  if p = «rav-assi» then decide ((words.drop 13).take 3 = ["דאמר", "רב", "אסי"]) else
  if p = «marta-the-daughter-of-boethus» then decide ((words.drop 20).take 3 = ["מרתא", "בת", "ביתוס"]) else
  if p = «yannai» then decide ((words.drop 23).take 2 = ["לינאי", "מלכא"]) else
  if p = «yehoshua-b-gamla» then decide ((words.drop 28).take 3 = ["ליהושע", "בן", "גמלא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «marta-the-daughter-of-boethus» = true ∧
     inPassage «yannai» = true ∧
     inPassage «yehoshua-b-gamla» = true ∧
     (words.drop 16).take 5 = ["תרקבא", "דדינרי", "עיילה", "ליה", "מרתא"]) ∧
    (appointedProperly a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «marta-the-daughter-of-boethus» = true ∧
     inPassage «yannai» = true ∧
     inPassage «yehoshua-b-gamla» = true ∧
     (words.drop 34).take 6 = ["כהן", "גדול", "שמת", "אחיו", "חולץ", "ולא"]) ∧
    (mayLevirate true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BoughtHighPriesthoodAndTheHighPriestsLevirate
