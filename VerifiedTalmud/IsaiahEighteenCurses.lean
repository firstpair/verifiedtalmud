import VerifiedTalmud.Catalog
/-! 14a:7. Count the verse quoted at the end as one more after the eighteen curses in Rav Dimi’s report. Number the statements in order from one. -/
namespace Talmud.IsaiahEighteenCurses
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "שמונה", "עשרה", "קללות", "קילל", "ישעיה", "את", "ישראל", "ולא", "נתקררה", "דעתו", "עד", "שאמר", "להם", "המקרא", "הזה", "(ישעיהו", "ג,", "ה)", "ירהבו", "הנער", "בזקן", "והנקלה", "בנכבד"]

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  if p = «isaiah» then decide ((words.drop 9).take 1 = ["ישעיה"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 5).take 7 = ["שמונה", "עשרה", "קללות", "קילל", "ישעיה", "את", "ישראל"]) ∧
    (c = 18 → c + 1 = 19) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 12).take 8 = ["ולא", "נתקררה", "דעתו", "עד", "שאמר", "להם", "המקרא", "הזה"]) ∧
    (1 ≤ k → k ≤ 18 → k < 19) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IsaiahEighteenCurses
