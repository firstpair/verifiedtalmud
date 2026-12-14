import VerifiedTalmud.Catalog
/-! 148a:3–5. The first flag marks fruit kept for the giver himself. The second records the principle that a person retains generously for himself. A true flag marks the stipulation that the upper story is his. The Rabbi Abba who speaks to Rav Ashi is not identified here. -/
namespace Talmud.PalmTreeAndItsFruit
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "דקל", "לאחד", "ופירותיו", "לאחר", "מהו", "מי", "שייר", "מקום", "פירי", "או", "לא", "שייר", "אם", "תמצי", "לומר", "לאחר", "לא", "הוי", "שיור", "לעצמו", "חוץ", "מפירותיו", "מהו"]
def paragraph4 : List String := ["אמר", "רבא", "אמר", "רב", "נחמן", "אם", "תמצי", "לומר", "דקל", "לאחד", "ופירותיו", "לאחר", "לא", "הוי", "שיור", "מקום", "פירי", "דקל", "לאחד", "ושייר", "פירותיו", "לפניו", "שייר", "מקום", "פירי", "מאי", "טעמא", "כל", "לגבי", "נפשיה", "בעין", "יפה", "משייר"]
def paragraph5 : List String := ["אמר", "ליה", "ר'", "אבא", "לרב", "אשי", "אנן", "אדרבי", "שמעון", "בן", "לקיש", "מתנינן", "לה", "דאמר", "רבי", "שמעון", "בן", "לקיש", "המוכר", "בית", "לחבירו", "ואמר", "לו", "על", "מנת", "שדיוטא", "העליונה", "שלי", "דיוטא", "העליונה", "שלו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev retains (forSelf generousToSelf : Bool) := forSelf && generousToSelf
abbrev upperKept (stipulated : Bool) := stipulated

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 25).take 3 = ["אמר", "רבא", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 28).take 3 = ["רב", "נחמן", "אם"]) else
  if p = «rav-ashi» then decide ((words.drop 62).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 73).take 4 = ["שמעון", "בן", "לקיש", "המוכר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 52).take 6 = ["כל", "לגבי", "נפשיה", "בעין", "יפה", "משייר"]) ∧
    (retains s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 81).take 8 = ["על", "מנת", "שדיוטא", "העליונה", "שלי", "דיוטא", "העליונה", "שלו"]) ∧
    (upperKept t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PalmTreeAndItsFruit
