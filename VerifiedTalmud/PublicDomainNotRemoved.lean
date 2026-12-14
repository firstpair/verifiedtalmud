import VerifiedTalmud.Catalog
/-! 59b:6–7. The flags mark an eruv attempted along the length or across the width. Count the inner and the outer courtyard. -/
namespace Talmud.PublicDomainNotRemoved
open Catalog

def paragraph6 : List String := ["איכא", "דאמרי", "אמר", "רב", "פפא", "לא", "תימא", "לארכה", "הוא", "דלא", "מערבין", "אבל", "לרחבה", "מערבין", "אלא", "אפילו", "לרחבה", "נמי", "לא", "מערבין"]
def paragraph7 : List String := ["כמאן", "כר\"ע", "אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "התם", "אלא", "בשתי", "חצירות", "זו", "לפנים", "מזו", "דפנימית", "אחדא", "לדשא", "ומשתמשא", "אבל", "הכא", "מי", "מצו", "מסלקי", "רה\"ר", "מהכא"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayJoin (lengthwise widthwise : Bool) := !(lengthwise || widthwise)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 1 = ["פפא"]) else
  false

theorem textualCase (l w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 6 = ["אלא", "אפילו", "לרחבה", "נמי", "לא", "מערבין"]) ∧
    (mayJoin l w = true ↔ l = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

theorem consequence (i o : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 32).take 5 = ["בשתי", "חצירות", "זו", "לפנים", "מזו"]) ∧
    (i = 1 → o = 1 → i + o = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PublicDomainNotRemoved
