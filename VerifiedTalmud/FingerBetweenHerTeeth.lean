import VerifiedTalmud.Catalog
/-! 52a:5–6. That they differ on a husband who vows against his wife, with Abaye siding with Rabbi Eliezer and Rava with Rabbi Yehoshua. The Gemara then rejects this. The first flag records that he upheld her vow, the second selects Rabbi Eliezer, for whom he put the finger between her teeth. For Rabbi Yehoshua she put it there herself. -/
namespace Talmud.FingerBetweenHerTeeth
open Catalog

def paragraph5 : List String := ["מאי", "לאו", "במדיר", "אשת", "כהן", "קמיפלגי", "ואביי", "דאמר", "כרבי", "אליעזר", "ורבא", "דאמר", "כרבי", "יהושע"]
def paragraph6 : List String := ["לא", "הכא", "במאי", "עסקינן", "כגון", "שנדרה", "איהי", "וקיים", "לה", "הוא", "ר'", "אליעזר", "סבר", "הוא", "נותן", "אצבע", "בין", "שיניה", "ורבי", "יהושע", "סבר", "היא", "נתנה", "אצבע", "בין", "שיניה"]

def words : List String := paragraph5 ++ paragraph6
abbrev suggested (abayeLikeEliezer ravaLikeYehoshua : Bool) := abayeLikeEliezer && ravaLikeYehoshua
abbrev husbandBears (upheld eliezerView : Bool) := upheld && eliezerView

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 2 = ["ואביי", "דאמר"]) else
  if p = «rava» then decide ((words.drop 10).take 2 = ["ורבא", "דאמר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["כרבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 12).take 2 = ["כרבי", "יהושע"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 2).take 4 = ["במדיר", "אשת", "כהן", "קמיפלגי"]) ∧
    (suggested a r = true ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 5 = ["הוא", "נותן", "אצבע", "בין", "שיניה"]) ∧
    (husbandBears true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FingerBetweenHerTeeth
