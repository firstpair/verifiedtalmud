import VerifiedTalmud.Catalog
/-! 101b:6–7. In order, the flags stand for Nahshon’s offering, the eighth day offering and the new moon offering. With the last identified, the count excludes both others. Counterfactual using only the numerical premise. Exactly one of the two other flags would have to hold. -/
namespace Talmud.MosesThreeGoats
open Catalog

def paragraph6 : List String := ["דתניא", "(ויקרא", "י,", "טז)", "ואת", "שעיר", "החטאת", "דרש", "דרש", "משה", "שעיר", "זו", "שעיר", "נחשון", "חטאת", "זו", "חטאת", "שמיני", "דרש", "שעיר", "של", "ראש", "חודש"]
def paragraph7 : List String := ["יכול", "שלשתן", "נשרפו", "ת\"ל", "והנה", "שורף", "אחד", "נשרף", "ולא", "שלשתן", "נשרפו", "דרש", "דרש", "שתי", "דרישות", "למה", "אמר", "להו", "מפני", "מה", "חטאת", "זו", "נשרפה", "ואלו", "מונחות", "ואיני", "יודע", "איזהו", "כשהוא", "אומר", "(ויקרא", "י,", "יז)", "ואותה", "נתן", "לכם", "לשאת", "את", "עון", "העדה", "הוי", "אומר", "זה", "שעיר", "של", "ראש", "חודש"]

def words : List String := paragraph6 ++ paragraph7
def countBurnt (n e m : Bool) := n.toNat + e.toNat + m.toNat

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 9).take 1 = ["משה"]) else
  if p = «nachshon-ben-aminadav» then decide ((words.drop 13).take 1 = ["נחשון"]) else
  false

theorem textualCase (n e m : Bool) :
    (inPassage «moses» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 12).take 2 = ["שעיר", "נחשון"] ∧
     (words.drop 16).take 2 = ["חטאת", "שמיני"] ∧
     (words.drop 29).take 2 = ["אחד", "נשרף"] ∧
     (words.drop 65).take 5 = ["זה", "שעיר", "של", "ראש", "חודש"]) ∧
    ((countBurnt n e m = 1 ∧ m = true) ↔ (n = false ∧ e = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> cases m <;> decide

theorem consequence (n e : Bool) :
    (inPassage «moses» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 7).take 3 = ["דרש", "דרש", "משה"] ∧
     (words.drop 29).take 5 = ["אחד", "נשרף", "ולא", "שלשתן", "נשרפו"] ∧
     (words.drop 46).take 2 = ["ואלו", "מונחות"]) ∧
    ((countBurnt n e false = 1) ↔ n ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases e <;> decide

end Talmud.MosesThreeGoats
