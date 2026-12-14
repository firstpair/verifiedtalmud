import VerifiedTalmud.Catalog
/-! 105b:8–9. The flags record whether the student is as worthy as the teacher and whether such a match is required. The reply from Moses shows that no match is required. Abdan is not linked because his catalog identity is unsettled. The flags record whether the party is the man and whether that party is an adult. The word “man” in the passage limits only the man; his father is Rabbi Yosei, who is not named in these words. -/
namespace Talmud.SteppingOverTheHeads
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "וכי", "משה", "היה", "הגון", "ללמוד", "תורה", "מפי", "הגבורה", "אמר", "ליה", "וכי", "משה", "אתה", "אמר", "ליה", "וכי", "רבך", "אלהים", "הוא", "אמר", "רב", "יוסף", "שקליה", "רבי", "למטרפסיה", "דקאמר", "ליה", "רבך", "ולא", "רבי"]
def paragraph9 : List String := ["אדהכי", "אתיא", "יבמה", "לקמיה", "דרבי", "אמר", "ליה", "רבי", "לאבדן", "פוק", "בדקה", "לבתר", "דנפק", "אמר", "ליה", "ר'", "ישמעאל", "כך", "אמר", "אבא", "איש", "כתוב", "בפרשה", "אבל", "אשה", "בין", "גדולה", "בין", "קטנה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayLearn (studentAsWorthy mustMatchTeacher : Bool) := studentAsWorthy || !mustMatchTeacher
abbrev halitzaCounts (man adult : Bool) := !man || adult

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 3).take 2 = ["משה", "היה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 2 = ["רב", "יוסף"]) else
  if p = «rabi» then decide ((words.drop 39).take 2 = ["רבי", "לאבדן"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 48).take 2 = ["ישמעאל", "כך"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 2).take 8 = ["וכי", "משה", "היה", "הגון", "ללמוד", "תורה", "מפי", "הגבורה"]) ∧
    (mayLearn false m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 52).take 9 = ["איש", "כתוב", "בפרשה", "אבל", "אשה", "בין", "גדולה", "בין", "קטנה"]) ∧
    (halitzaCounts false a = true ∧ (halitzaCounts true a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SteppingOverTheHeads
