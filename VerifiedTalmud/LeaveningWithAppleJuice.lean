import VerifiedTalmud.Catalog
/-! 54a:1–2. In Rabbi Ḥanina ben Gamliel’s name it is said yes; Rav Kahana, unnamed here because the catalog has several, taught it in the name of Rabbi Ḥanina ben Teradyon. The flags mark apple juice used and following this view. A teruma apple mashed into dough that leavened it forbids the dough. The flags mark a teruma apple and leavening. -/
namespace Talmud.LeaveningWithAppleJuice
open Catalog

def paragraph1 : List String := ["בתפוחים", "משום", "רבי", "חנינא", "בן", "גמליאל", "אמרו", "מחמיצין", "רב", "כהנא", "מתני", "לה", "ברבי", "חנינא", "בן", "תרדיון"]
def paragraph2 : List String := ["כמאן", "אזלא", "הא", "דתנן", "תפוח", "שריסקו", "ונתנו", "בתוך", "העיסה", "וחימצה", "הרי", "זו", "אסורה"]

def words : List String := paragraph1 ++ paragraph2
abbrev properLeaven (appleJuice followsHanina : Bool) := !appleJuice || followsHanina
abbrev doughForbidden (teruma leavened : Bool) := teruma && leavened

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 2).take 4 = ["רבי", "חנינא", "בן", "גמליאל"]) else
  if p = «rabbi-hananyah-b-teradyon» then decide ((words.drop 12).take 4 = ["ברבי", "חנינא", "בן", "תרדיון"]) else
  false

theorem textualCase (j h : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 1).take 7 = ["משום", "רבי", "חנינא", "בן", "גמליאל", "אמרו", "מחמיצין"]) ∧
    (properLeaven j h = false ↔ (j = true ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases h <;> decide

theorem consequence (t l : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 20).take 9 = ["תפוח", "שריסקו", "ונתנו", "בתוך", "העיסה", "וחימצה", "הרי", "זו", "אסורה"]) ∧
    (doughForbidden t l = true ↔ (t = true ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.LeaveningWithAppleJuice
