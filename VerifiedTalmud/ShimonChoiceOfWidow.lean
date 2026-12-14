import VerifiedTalmud.Catalog
/-! 96b:5–6. Restrict to plans including levirate marriage, with release for the other widow. Each flag indicates marriage to that widow. Under the Mishnah’s stated conditions, the plan marrying the second and releasing the first is common to both readings. -/
namespace Talmud.ShimonChoiceOfWidow
open Catalog

def paragraph5 : List String := ["מתני׳", "בן", "תשע", "שנים", "ויום", "אחד", "שבא", "על", "יבמתו", "ומת", "חולצת", "ולא", "מתייבמת", "נשא", "אשה", "ומת", "הרי", "זו", "פטורה", "בן", "תשע", "שנים", "ויום", "אחד", "שבא", "על", "יבמתו", "ומשהגדיל", "נשא", "אשה", "אחרת", "ומת", "אם", "לא", "ידע", "את", "הראשונה", "משהגדיל", "הראשונה", "חולצת", "ולא", "מתייבמת", "והשנייה", "או", "חולצת", "או", "מתייבמת"]
def paragraph6 : List String := ["רבי", "שמעון", "אומר", "מייבם", "לאי", "זו", "שירצה", "וחולץ", "לשנייה", "אחד", "שהוא", "בן", "ט'", "שנים", "ויום", "אחד", "ואחד", "שהוא", "בן", "עשרים", "שלא", "הביא", "שתי", "שערות:"]

def words : List String := paragraph5 ++ paragraph6
abbrev firstReading (first second : Bool) := !first && second
abbrev shimonChoice (first second : Bool) := first != second

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 48).take 1 = ["שמעון"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 38).take 4 = ["הראשונה", "חולצת", "ולא", "מתייבמת"] ∧
     (words.drop 47).take 7 = ["רבי", "שמעון", "אומר", "מייבם", "לאי", "זו", "שירצה"]) ∧
    (shimonChoice a b = true ∧ firstReading a b = false ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 5 = ["והשנייה", "או", "חולצת", "או", "מתייבמת"] ∧
     (words.drop 54).take 2 = ["וחולץ", "לשנייה"]) ∧
    (shimonChoice a b = true ∧ firstReading a b = true ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShimonChoiceOfWidow
