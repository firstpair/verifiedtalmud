import VerifiedTalmud.Catalog
/-! 29b:5. Under Rava’s ratio of three parts water per part wine, four times the undiluted amount gives the entire mixed cup. This explains the quarter of a quarter-log in the discussion. Any two mixtures satisfying the stated ratio and filling the same measure have the same amounts of wine and water. This concerns the wine analogy in the discussion of beer. -/
namespace Talmud.RavaAndTheDilutedCup
open Catalog

def words : List String := ["ובכמה", "מערבין", "סבר", "רב", "אחא", "בריה", "דרב", "יוסף", "קמיה", "דרב", "יוסף", "למימר", "בתרין", "רבעי", "שכרא", "כדתנן", "המוציא", "יין", "כדי", "מזיגת", "הכוס", "ותני", "עלה", "כדי", "מזיגת", "כוס", "יפה", "מאי", "כוס", "יפה", "כוס", "של", "ברכה", "ואמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "כוס", "של", "ברכה", "צריך", "שיהא", "בו", "רובע", "רביעית", "כדי", "שימזגנו", "ויעמוד", "על", "רביעית", "וכדרבא", "דאמר", "רבא", "כל", "חמרא", "דלא", "דרי", "על", "חד", "תלת", "מיא", "לאו", "חמרא", "הוא"]

def mixed (wine water : Nat) := wine + water

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 6).take 2 = ["דרב", "יוסף"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 34).take 1 = ["ר\"נ"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 36).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rava» then decide ((words.drop 54).take 1 = ["רבא"]) else
  false

theorem textualCase (wine water : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 59).take 4 = ["על", "חד", "תלת", "מיא"] ∧
     (words.drop 47).take 5 = ["כדי", "שימזגנו", "ויעמוד", "על", "רביעית"]) ∧
    (water = 3 * wine → mixed wine water = 4 * wine) := by
  refine ⟨by decide, ?_⟩
  unfold mixed
  omega

theorem consequence (x y u v : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 8 = ["כוס", "של", "ברכה", "צריך", "שיהא", "בו", "רובע", "רביעית"] ∧
     (words.drop 59).take 4 = ["על", "חד", "תלת", "מיא"]) ∧
    (y = 3*x → v = 3*u → mixed x y = mixed u v → x = u ∧ y = v) := by
  refine ⟨by decide, ?_⟩
  unfold mixed
  omega

end Talmud.RavaAndTheDilutedCup
