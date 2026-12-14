import VerifiedTalmud.Catalog
/-! 25b:7–8. The first flag says the beit haperas was trodden, the second that a person blew over it as he walked. Blowing away bone fragments as one goes makes the path pure for the Paschal lamb. A trodden beit haperas is pure for those preparing the Paschal lamb, since the Rabbis did not uphold their decree where karet is at stake. -/
namespace Talmud.BlowingOverTheBeitHaPeras
open Catalog

def paragraph7 : List String := ["מאי", "בודקין", "אמר", "רב", "יהודה", "אמר", "שמואל", "מנפח", "אדם", "בית", "הפרס", "והולך"]
def paragraph8 : List String := ["ור'", "חייא", "בר", "אבא", "משמיה", "דעולא", "אמר", "בית", "הפרס", "שנדש", "טהור", "לעושי", "פסח", "לא", "העמידו", "דבריהן", "במקום", "כרת"]

def words : List String := paragraph7 ++ paragraph8
abbrev pureForPesach (trodden checkedByBlowing : Bool) : Bool := trodden || checkedByBlowing

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 12).take 4 = ["ור'", "חייא", "בר", "אבא"]) else
  if p = «ulla» then decide ((words.drop 16).take 2 = ["משמיה", "דעולא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 7).take 5 = ["מנפח", "אדם", "בית", "הפרס", "והולך"]) ∧
    (pureForPesach false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 19).take 6 = ["בית", "הפרס", "שנדש", "טהור", "לעושי", "פסח"]) ∧
    (pureForPesach true c = true ∧ (pureForPesach t c = false ↔ t = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.BlowingOverTheBeitHaPeras
