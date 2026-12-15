import VerifiedTalmud.Catalog
/-! 7a:12–13. Rabbi Yehoshua ben Levi: a non-kosher animal never conceives from a kosher one nor the reverse, nor large from small, nor domestic from wild. The first flag marks a wild animal conceiving from a domestic one, the second Rabbi Eliezer’s circle. Except Rabbi Eliezer (ben Hyrcanus, taken from the plain name) and those who disputed with him, who said a wild animal conceives from a domestic one. -/
namespace Talmud.NoImpregnationAcrossKinds
open Catalog

def paragraph12 : List String := ["והאמר", "ר'", "יהושע", "בן", "לוי", "לעולם", "אין", "מתעברת", "לא", "טמאה", "מן", "הטהור", "ולא", "טהורה", "מן", "הטמא", "ולא", "גסה", "מן", "הדקה", "ולא", "דקה", "מן", "הגסה", "ולא", "בהמה", "מן", "חיה", "ולא", "חיה", "מן", "בהמה"]
def paragraph13 : List String := ["חוץ", "מר'", "אליעזר", "ומחלוקתו", "שהיו", "אומרים", "חיה", "מתעברת", "מבהמה"]

def words : List String := paragraph12 ++ paragraph13
abbrev impregnates (wildFromDomestic eliezer : Bool) : Bool := wildFromDomestic && eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 33).take 2 = ["מר'", "אליעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 11 = ["לעולם", "אין", "מתעברת", "לא", "טמאה", "מן", "הטהור", "ולא", "טהורה", "מן", "הטמא"]) ∧
    (impregnates w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 5 = ["שהיו", "אומרים", "חיה", "מתעברת", "מבהמה"]) ∧
    (impregnates true true = true ∧ impregnates false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NoImpregnationAcrossKinds
