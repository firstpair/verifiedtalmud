import VerifiedTalmud.Catalog
/-! 17a:7–9. Lest he harvest them in impure baskets, whose impurity gives the liquid the status of willfully placed; the first flag marks willful wetting, the second the rule of the impure vessel. He squeezes a cluster by hand to test it and sprinkles the juice, which is willful wetting whatever the vessel rule. -/
namespace Talmud.GrapesInImpureBaskets
open Catalog

def paragraph7 : List String := ["מ\"ט", "אמר", "(ר')", "זעירי", "אמר", "ר'", "חנינא", "גזירה", "שמא", "יבצרנו", "בקופות", "טמאות"]
def paragraph8 : List String := ["הניחא", "למ\"ד", "כלי", "טמא", "חושב", "משקין", "שפיר", "אלא", "למ\"ד", "אין", "כלי", "טמא", "חושב", "משקין", "מאי", "איכא", "למימר", "אלא", "אמר", "זעירי", "אמר", "ר'", "חנינא", "גזירה", "שמא", "יבצרנו", "בקופות", "מזופפות"]
def paragraph9 : List String := ["רבא", "אמר", "גזירה", "משום", "הנושכות", "(דאמר)", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "פעמים", "שאדם", "הולך", "לכרמו", "לידע", "אם", "הגיעו", "ענבים", "לבצירה", "או", "לא", "ונוטל", "אשכול", "ענבים", "לסוחטו", "ומזלף", "על", "גבי", "ענבים", "ובשעת", "בצירה", "עדיין", "משקה", "טופח", "עליהם:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev renderSusceptible (willful impureVesselRule : Bool) := willful || impureVesselRule

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 3).take 2 = ["זעירי", "אמר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 6).take 3 = ["חנינא", "גזירה", "שמא"]) else
  if p = «rava» then decide ((words.drop 40).take 3 = ["רבא", "אמר", "גזירה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 47).take 3 = ["נחמן", "אמר", "רבה"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 49).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 7).take 5 = ["גזירה", "שמא", "יבצרנו", "בקופות", "טמאות"]) ∧
    (renderSusceptible w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 63).take 4 = ["ונוטל", "אשכול", "ענבים", "לסוחטו"]) ∧
    (renderSusceptible true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GrapesInImpureBaskets
