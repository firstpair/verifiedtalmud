import VerifiedTalmud.Catalog
/-! 108a:10–12. A woman with her husband need not recline unless she is an important woman. The flags mark being with her husband and being important. You need not recline: the fear of your teacher is like the fear of Heaven. The first flag marks a student with his teacher, the second a teacher of Torah (the baraita that requires reclining is set aside for a carpenter’s apprentice). Abaye’s first teacher, “Master”, is Rabba in the English but unnamed in the Hebrew. -/
namespace Talmud.ReclineOrFearYourTeacher
open Catalog

def paragraph10 : List String := ["אשה", "אצל", "בעלה", "לא", "בעיא", "הסיבה", "ואם", "אשה", "חשובה", "היא", "צריכה", "הסיבה", "בן", "אצל", "אביו", "בעי", "הסיבה", "איבעיא", "להו", "תלמיד", "אצל", "רבו", "מאי"]
def paragraph11 : List String := ["ת\"ש", "(אמר)", "אביי", "כי", "הוינן", "בי", "מר", "זגינן", "אבירכי", "דהדדי", "כי", "אתינן", "לבי", "רב", "יוסף", "אמר", "לן", "לא", "צריכתו", "מורא", "רבך", "כמורא", "שמים"]
def paragraph12 : List String := ["מיתיבי", "עם", "הכל", "אדם", "מיסב", "ואפילו", "תלמיד", "אצל", "רבו", "כי", "תניא", "ההיא", "בשוליא", "דנגרי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev mustRecline (withHusband important : Bool) : Bool := !withHusband || important
abbrev studentReclines (withTeacher torahTeacher : Bool) : Bool := !(withTeacher && torahTeacher)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 25).take 3 = ["אביי", "כי", "הוינן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 35).take 3 = ["לבי", "רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 12 = ["אשה", "אצל", "בעלה", "לא", "בעיא", "הסיבה", "ואם", "אשה", "חשובה", "היא", "צריכה", "הסיבה"]) ∧
    (mustRecline true false = false ∧ mustRecline true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 40).take 6 = ["לא", "צריכתו", "מורא", "רבך", "כמורא", "שמים"]) ∧
    (studentReclines true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ReclineOrFearYourTeacher
