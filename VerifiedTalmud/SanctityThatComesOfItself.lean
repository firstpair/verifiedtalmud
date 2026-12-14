import VerifiedTalmud.Catalog
/-! 6b:1–4. The first flag marks sanctity that arises by itself, as a firstborn’s does; the second a case of certain sanctity. A firstborn is sanctified of itself and so stays forbidden even in doubt; on Rabba’s distinction a person’s consecration of a disputed bathhouse is assumed to carry no such force while ownership is in doubt. Rav Ḥananya and Rav Oshaya are not named in the model. -/
namespace Talmud.SanctityThatComesOfItself
open Catalog

def paragraph1 : List String := ["מסותא", "דהוו", "מנצו", "עלה", "בי", "תרי", "האי", "אמר", "דידי", "הוא", "והאי", "אמר", "דידי", "הוא", "קם", "חד", "מינייהו", "אקדשה", "פרשי", "מינה", "רב", "חנניה", "ורב", "אושעיא", "וכולהו", "רבנן", "וא\"ל", "רב", "אושעיא", "לרבה", "כי", "אזלת", "קמיה", "דרב", "חסדא", "לכפרי", "בעי", "מיניה"]
def paragraph2 : List String := ["כי", "אתא", "לסורא", "א\"ל", "רב", "המנונא", "מתני׳", "היא", "ספק", "בכורות", "אחד", "בכור", "אדם", "ואחד", "בכור", "בהמה", "בין", "טהורים", "בין", "טמאים", "המוציא", "מחבירו", "עליו", "הראיה", "ותני", "עלה", "אסורים", "בגיזה", "ובעבודה"]
def paragraph3 : List String := ["והא", "הכא", "דאמר", "תקפו", "כהן", "אין", "מוציאין", "אותו", "מידו", "דקתני", "המע\"ה", "וכי", "לא", "תקפו", "אסורין", "בגיזה", "ובעבודה"]
def paragraph4 : List String := ["אמר", "ליה", "רבה", "קדושת", "בכור", "קאמרת", "לעולם", "אימא", "לך", "תקפו", "כהן", "מוציאין", "אותו", "מידו", "ואפילו", "הכי", "אסורים", "בגיזה", "ובעבודה", "דקדושה", "הבאה", "מאליה", "שאני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev forbiddenUse (selfSanctity certain : Bool) := selfSanctity || certain

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 33).take 2 = ["דרב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 84).take 3 = ["אמר", "ליה", "רבה"]) else
  if p = «rav-hamnuna-(ii)» then decide ((words.drop 42).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-hamnuna-(ii)» = true ∧
     (words.drop 64).take 3 = ["אסורים", "בגיזה", "ובעבודה"]) ∧
    (forbiddenUse true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-hamnuna-(ii)» = true ∧
     (words.drop 103).take 4 = ["דקדושה", "הבאה", "מאליה", "שאני"]) ∧
    (forbiddenUse true false = true ∧ forbiddenUse false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SanctityThatComesOfItself
