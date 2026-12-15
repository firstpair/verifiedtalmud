import VerifiedTalmud.Catalog
/-! 16a:4–6. The flags mark that he is “the Jew” and that he “sits at the king’s gate”. Haman asks which Mordecai, as there are many among the Jews; the king adds “who sits at the king’s gate”, and only both together identify him. The flags mark the horse and garment and the extra village or river. The king says: give him that too, let nothing fall of all you said; so he gets the extra only alongside the original honors. -/
namespace Talmud.MordecaiIdentifiedAndHonored
open Catalog

def paragraph4 : List String := ["ועשה", "כן", "למרדכי", "אמר", "ליה", "מנו", "מרדכי", "אמר", "ליה", "(אסתר", "ו,", "י)", "היהודי", "אמר", "ליה", "טובא", "מרדכי", "איכא", "ביהודאי", "אמר", "ליה", "(אסתר", "ו,", "י)", "היושב", "בשער", "המלך"]
def paragraph5 : List String := ["אמר", "ליה", "סגי", "ליה", "בחד", "דיסקרתא", "אי", "נמי", "בחד", "נהרא", "אמר", "ליה", "הא", "נמי", "הב", "ליה", "אל", "תפל", "דבר", "מכל", "אשר", "דברת"]
def paragraph6 : List String := ["ויקח", "המן", "את", "הלבוש", "ואת", "הסוס", "אזל", "אשכחיה", "דיתבי", "רבנן", "קמיה", "ומחוי", "להו", "הלכות", "קמיצה", "לרבנן", "כיון", "דחזייה", "מרדכי", "דאפיק", "לקבליה", "וסוסיה", "מיחד", "בידיה", "מירתת", "אמר", "להו", "לרבנן", "האי", "רשיעא", "למיקטל", "נפשי", "קא", "אתי", "זילו", "מקמיה", "די", "לא", "תכוו", "בגחלתו", "בההיא", "שעתא", "נתעטף", "מרדכי", "וקם", "ליה", "לצלותא", "אתא", "המן", "ויתיב", "ליה", "קמייהו", "ואוריך", "עד", "דסליק", "מרדכי", "לצלותיה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev identified (jew sitsAtGate : Bool) : Bool := jew && sitsAtGate
abbrev honorsGiven (horseAndGarment extra : Bool) : Bool := horseAndGarment && extra

def inPassage (p : Person) : Bool :=
  if p = «mordekhai» then decide ((words.drop 6).take 1 = ["מרדכי"]) else
  if p = «haman» then decide ((words.drop 50).take 1 = ["המן"]) else
  false

theorem textualCase (j g : Bool) :
    (inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 15).take 4 = ["טובא", "מרדכי", "איכא", "ביהודאי"]) ∧
    (identified j g = true ↔ j = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases g <;> decide

theorem consequence (h e : Bool) :
    (inPassage «mordekhai» = true ∧
     inPassage «haman» = true ∧
     (words.drop 29).take 4 = ["סגי", "ליה", "בחד", "דיסקרתא"]) ∧
    (honorsGiven h e = true → h = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases e <;> decide

end Talmud.MordecaiIdentifiedAndHonored
