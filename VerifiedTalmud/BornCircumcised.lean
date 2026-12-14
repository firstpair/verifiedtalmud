import VerifiedTalmud.Catalog
/-! 135a:6–8. True records the first tanna and false Rabbi Shimon ben Elazar. The father in the following story, Rav Adda bar Ahava, has a namesake in the catalog and is not modeled. Rabba treats the hidden foreskin as a doubt and Rav Yosef as a certainty. The model assumes that only a certain obligation sets aside Shabbat. -/
namespace Talmud.BornCircumcised
open Catalog

def paragraph6 : List String := ["איתמר", "רב", "אמר", "הלכה", "כת\"ק", "ושמואל", "אמר", "הלכה", "כר\"ש", "בן", "אלעזר"]
def paragraph7 : List String := ["רב", "אדא", "בר", "אהבה", "אתיליד", "ליה", "ההוא", "ינוקא", "כשהוא", "מהול", "אהדריה", "אתליסר", "מהולאי", "עד", "דשוייה", "כרות", "שפכה", "אמר", "תיתי", "לי", "דעברי", "אדרב"]
def paragraph8 : List String := ["אמר", "ליה", "רב", "נחמן", "ואדשמואל", "לא", "עבר", "אימר", "דאמר", "שמואל", "בחול", "בשבת", "מי", "אמר", "הוא", "סבר", "ודאי", "ערלה", "כבושה", "היא", "דאיתמר", "רבה", "אמר", "חיישינן", "שמא", "ערלה", "כבושה", "היא", "רב", "יוסף", "אמר", "ודאי", "ערלה", "כבושה", "היא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev followsFirstTanna (p : Person) : Option Bool := if p = «rav» then some true else if p = «shmuel-(amora)» then some false else none
abbrev overrides (certain : Bool) := certain

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["איתמר", "רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["ושמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 36).take 1 = ["נחמן"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 54).take 2 = ["רבה", "אמר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 62).take 1 = ["יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["איתמר", "רב", "אמר", "הלכה"] ∧
     (words.drop 5).take 3 = ["ושמואל", "אמר", "הלכה"]) ∧
    (followsFirstTanna «rav» = some true ∧ followsFirstTanna «shmuel-(amora)» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 56).take 12 = ["חיישינן", "שמא", "ערלה", "כבושה", "היא", "רב", "יוסף", "אמר", "ודאי", "ערלה", "כבושה", "היא"]) ∧
    (overrides c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BornCircumcised
