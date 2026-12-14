import VerifiedTalmud.Catalog
/-! 3b:2–3. As the world cannot be without winds, it cannot be without Israel. Mentioning the wind needs no repetition, since the wind is never withheld. Mentioning rain does. Rabbi Ḥanina is named by abbreviation and is not modeled. -/
namespace Talmud.WindsNeverWithheld
open Catalog

def paragraph2 : List String := ["(אלא)", "רוחות", "מנא", "לן", "דלא", "מיעצרי", "א\"ר", "יהושע", "בן", "לוי", "דאמר", "קרא", "(זכריה", "ב,", "י)", "כי", "כארבע", "רוחות", "השמים", "פרשתי", "אתכם", "נאם", "ה'", "מאי", "קאמר", "להו", "אילימא", "הכי", "קאמר", "להו", "הקב\"ה", "לישראל", "דבדרתינכו", "בארבע", "רוחי", "דעלמא", "אי", "הכי", "כארבע", "בארבע", "מיבעי", "ליה", "אלא", "הכי", "קאמר", "כשם", "שאי", "אפשר", "לעולם", "בלא", "רוחות", "כך", "א\"א", "לעולם", "בלא", "ישראל"]
def paragraph3 : List String := ["א\"ר", "חנינא", "הלכך", "בימות", "החמה", "אמר", "משיב", "הרוח", "אין", "מחזירין", "אותו", "אמר", "מוריד", "הגשם", "מחזירין", "אותו"]

def words : List String := paragraph2 ++ paragraph3
abbrev worldStands (winds israel : Bool) := winds && israel
abbrev mustRepeat (summer mentionedRain : Bool) := summer && mentionedRain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 7).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (w i : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 45).take 6 = ["כשם", "שאי", "אפשר", "לעולם", "בלא", "רוחות"]) ∧
    (worldStands w i = true ↔ (w = true ∧ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 67).take 5 = ["אמר", "מוריד", "הגשם", "מחזירין", "אותו"]) ∧
    (mustRepeat true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WindsNeverWithheld
