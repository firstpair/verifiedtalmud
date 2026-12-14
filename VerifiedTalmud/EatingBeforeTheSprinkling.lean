import VerifiedTalmud.Catalog
/-! 14b:13–14. The first flag marks Reish Lakish’s view; the second, eating after the sprinkling. He derives the prohibition from “his impurity”, written of meat after sprinkling. -/
namespace Talmud.EatingBeforeTheSprinkling
open Catalog

def paragraph13 : List String := ["ואכתי", "להכי", "הוא", "דאתא", "ההוא", "מיבעי", "ליה", "לטמא", "שאכל", "בשר", "קדש", "לפני", "זריקת", "דמים", "דאיתמר", "טמא", "שאכל", "בשר", "קדש", "לפני", "זריקת", "דמים", "ריש", "לקיש", "אומר", "לוקה", "רבי", "יוחנן", "אומר", "אינו", "לוקה"]
def paragraph14 : List String := ["ריש", "לקיש", "אומר", "לוקה", "בכל", "קדש", "לא", "תגע", "לא", "שנא", "לפני", "זריקה", "ולא", "שנא", "לאחר", "זריקה", "רבי", "יוחנן", "אומר", "אינו", "לוקה", "רבי", "יוחנן", "לטעמיה", "דאמר", "קרא", "טומאתו", "טומאתו", "וכי", "כתיב", "טומאתו", "לאחר", "זריקה", "הוא", "דכתיב", "ההיא", "מבכל", "קדש", "נפקא"]

def words : List String := paragraph13 ++ paragraph14
abbrev flogged (lakishView afterSprinkling : Bool) := lakishView || afterSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 22).take 3 = ["ריש", "לקיש", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 3 = ["רבי", "יוחנן", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 8 = ["לקיש", "אומר", "לוקה", "רבי", "יוחנן", "אומר", "אינו", "לוקה"]) ∧
    (flogged true a = true ∧ flogged false false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 59).take 7 = ["וכי", "כתיב", "טומאתו", "לאחר", "זריקה", "הוא", "דכתיב"]) ∧
    (flogged false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EatingBeforeTheSprinkling
