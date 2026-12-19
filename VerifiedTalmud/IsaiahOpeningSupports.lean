import VerifiedTalmud.Catalog
/-! 14a:8. Rav Dimi introduces the list at 14a:7. Model its first four expressions as explained in 14a:9–10. Support and staff signify mastery of Scripture and Mishnah. Bread and water stand for Talmud and aggadah. The four selected expressions receive four distinct interpretations. -/
namespace Talmud.IsaiahOpeningSupports
open Catalog

def words : List String := ["שמונה", "עשרה", "קללות", "מאי", "נינהו", "דכתיב", "(ישעיהו", "ג,", "א)", "כי", "הנה", "האדון", "ה'", "צבאות", "מסיר", "מירושלם", "ומיהודה", "משען", "ומשענה", "כל", "משען", "לחם", "וכל", "משען", "מים", "גבור", "ואיש", "מלחמה", "שופט", "ונביא", "וקוסם", "וזקן", "שר", "חמשים", "ונשוא", "פנים", "ויועץ", "וחכם", "חרשים", "ונבון", "לחש", "ונתתי", "נערים", "שריהם", "ותעלולים", "ימשלו", "בם", "וגו'"]

def context14ap7 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "שמונה", "עשרה", "קללות", "קילל", "ישעיה", "את", "ישראל", "ולא", "נתקררה", "דעתו", "עד", "שאמר", "להם", "המקרא", "הזה", "(ישעיהו", "ג,", "ה)", "ירהבו", "הנער", "בזקן", "והנקלה", "בנכבד"]
inductive Expression where
  | support | staff | bread | water
  deriving DecidableEq
inductive Study where
  | scripture | mishnah | talmud | aggadah
  deriving DecidableEq
def reading : Expression → Study
  | .support => .scripture
  | .staff => .mishnah
  | .bread => .talmud
  | .water => .aggadah
def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((context14ap7.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «isaiah» then decide ((context14ap7.drop 9).take 1 = ["ישעיה"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 5 = ["שמונה", "עשרה", "קללות", "מאי", "נינהו"] ∧
     (words.drop 17).take 2 = ["משען", "ומשענה"]) ∧
    (reading .support = .scripture ∧ reading .staff = .mishnah) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y : Expression) :
    (inPassage «rav-dimi» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 19).take 6 = ["כל", "משען", "לחם", "וכל", "משען", "מים"]) ∧
    (reading .bread = .talmud ∧ reading .water = .aggadah ∧ (reading x = reading y ↔ x = y)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.IsaiahOpeningSupports
