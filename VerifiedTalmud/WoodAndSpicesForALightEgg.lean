import VerifiedTalmud.Catalog
/-! 89b:7–8. Measures are counted in units, with two units cooking or seasoning a light egg. Wood and spices combine, so one unit of each makes him liable. Rabbi Yehuda’s view on the laundering materials is a separate clause. The reed taught earlier and the wood here share the measure of cooking a light egg; the mishna repeats it so that one does not think wood, useful for a small key, is liable in any amount. -/
namespace Talmud.WoodAndSpicesForALightEgg
open Catalog

def paragraph7 : List String := ["מתני׳", "המוציא", "עצים", "כדי", "לבשל", "ביצה", "קלה", "תבלין", "כדי", "לתבל", "ביצה", "קלה", "ומצטרפין", "זה", "עם", "זה", "קליפי", "אגוזין", "קליפי", "רמונים", "איסטיס", "ופואה", "כדי", "לצבוע", "בהן", "בגד", "קטן", "פי", "סבכה", "מי", "רגלים", "נתר", "ובורית", "קמוליא", "ואשלג", "כדי", "לכבס", "בגד", "קטן", "פי", "סבכה", "רבי", "יהודה", "אומר", "כדי", "להעביר", "את", "הכתם:"]
def paragraph8 : List String := ["גמ׳", "תנינא", "חדא", "זימנא", "קנה", "כדי", "לעשות", "קולמוס", "אם", "היה", "עב", "או", "מרוסס", "כדי", "לבשל", "ביצה", "קלה", "שבביצים", "טרופה", "ונתונה", "באילפס", "מהו", "דתימא", "התם", "הוא", "דלא", "חזי", "למידי", "אבל", "עצים", "דחזו", "לככא", "דאקלידא", "אפילו", "כל", "שהוא", "קמ\"ל:"]

def words : List String := paragraph7 ++ paragraph8
abbrev liable (wood spice needed : Nat) : Bool := decide (wood + spice ≥ needed)
abbrev measure (item : String) : String := if item = "wood" ∨ item = "thick reed" then "light egg" else "other"
abbrev sameMeasure (a b : String) : Bool := measure a == measure b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 41).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 4 = ["ומצטרפין", "זה", "עם", "זה"]) ∧
    (liable 1 1 2 = true ∧ liable 1 0 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 61).take 6 = ["כדי", "לבשל", "ביצה", "קלה", "שבביצים", "טרופה"]) ∧
    (sameMeasure "wood" "thick reed" = true ∧ measure "wood" = "light egg") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoodAndSpicesForALightEgg
