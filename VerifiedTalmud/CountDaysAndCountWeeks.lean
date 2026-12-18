import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 66a:10–13. Both the days and the weeks are counted. Add the six extra days to the fifty. -/
namespace Talmud.CountDaysAndCountWeeks
open Catalog

def paragraph10 : List String := ["אי", "מדרבן", "יוחנן", "בן", "זכאי", "דלמא", "כדאביי", "דאמר", "אביי", "מצוה", "למימני", "יומי", "ומצוה", "למימני", "שבועי"]
def paragraph11 : List String := ["אי", "מדרבי", "אליעזר", "ורבי", "יהושע", "ממאי", "דביום", "טוב", "ראשון", "קאי", "דלמא", "ביו\"ט", "אחרון", "קאי"]
def paragraph12 : List String := ["דרבי", "ישמעאל", "ור'", "יהודה", "בן", "בתירא", "לית", "להו", "פירכא"]
def paragraph13 : List String := ["אי", "מדרבי", "יוסי", "בר'", "יהודה", "הוה", "אמינא", "דלמא", "חמשין", "לבר", "מהני", "שיתא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev fulfilled (countsDays countsWeeks : Bool) := countsDays && countsWeeks

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 1).take 4 = ["מדרבן", "יוחנן", "בן", "זכאי"]) else
  if p = «abaye» then decide ((words.drop 7).take 2 = ["דאמר", "אביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 2 = ["מדרבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 18).take 2 = ["ורבי", "יהושע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 29).take 2 = ["דרבי", "ישמעאל"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 39).take 2 = ["מדרבי", "יוסי"]) else
  false

def attribution9 : List String := ["אמר", "רבא", "כולהו", "אית", "להו", "פירכא", "בר", "מתרתי", "תנאי", "בתראי", "בין", "במתניתא", "קמייתא", "בין", "במתניתא", "בתרייתא", "דלית", "להו", "פירכא"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution9.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «yehuda-ben-beteira-unspecified» then decide ((paragraph12.drop 2).take 4 = ["ור'", "יהודה", "בן", "בתירא"]) else
  false

theorem textualCase (d w : Bool) :
    (participant «rava» = true ∧
     participant «yehuda-ben-beteira-unspecified» = true) ∧
    ((inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 9).take 6 = ["מצוה", "למימני", "יומי", "ומצוה", "למימני", "שבועי"]) ∧
    (fulfilled d w = true ↔ (d = true ∧ w = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (fifty six : Nat) :
    (participant «rava» = true ∧
     participant «yehuda-ben-beteira-unspecified» = true) ∧
    ((inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 45).take 5 = ["דלמא", "חמשין", "לבר", "מהני", "שיתא"]) ∧
    (fifty = 50 → six = 6 → fifty + six = 56)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CountDaysAndCountWeeks
