import VerifiedTalmud.Catalog
/-! 19b:12–14. Flags: made for lying, made for roofing, large, and the view of Rabbi Eliezer. A mat made for lying is susceptible whatever its size. The first flag says the mat is large, the second selects Rabbi Eliezer’s view. Everyone agrees about a large mat; the first tanna presumes a small one is for lying. -/
namespace Talmud.SmallMatAndLargeMat
open Catalog

def paragraph12 : List String := ["(בשלמא", "לרבנן", "לא", "קשיא", "אלא", "לרבי", "אליעזר", "קשיא", "דתנן)", "רבי", "אליעזר", "אומר", "אחת", "קטנה", "ואחת", "גדולה", "עשאה", "לשכיבה", "מקבלת", "טומאה", "ואין", "מסככין", "בה", "טעמא", "דעשאה", "לשכיבה", "הא", "סתמא", "לסיכוך"]
def paragraph13 : List String := ["אימא", "סיפא", "עשאה", "לסיכוך", "מסככין", "בה", "ואינה", "מקבלת", "טומאה", "טעמא", "דעשאה", "לסיכוך", "הא", "סתמא", "לשכיבה"]
def paragraph14 : List String := ["אלא", "אמר", "רבא", "בגדולה", "כ\"ע", "לא", "פליגי", "דסתמא", "לסיכוך", "כי", "פליגי", "בקטנה", "תנא", "קמא", "סבר", "סתם", "קטנה", "לשכיבה", "ורבי", "אליעזר", "סבר", "סתם", "קטנה", "נמי", "לסיכוך"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev defaultRoofing (large eliezerView : Bool) := large || eliezerView
abbrev impure (madeForLying madeForRoofing large eliezer : Bool) := madeForLying || (!madeForRoofing && !defaultRoofing large eliezer)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 9).take 4 = ["רבי", "אליעזר", "אומר", "אחת"]) else
  if p = «rava» then decide ((words.drop 44).take 4 = ["אלא", "אמר", "רבא", "בגדולה"]) else
  false

theorem textualCase (r l e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 8 = ["אחת", "קטנה", "ואחת", "גדולה", "עשאה", "לשכיבה", "מקבלת", "טומאה"]) ∧
    (impure true r l e = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> cases e <;> decide

theorem consequence (l e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 47).take 6 = ["בגדולה", "כ\"ע", "לא", "פליגי", "דסתמא", "לסיכוך"]) ∧
    (defaultRoofing l e = false ↔ l = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

end Talmud.SmallMatAndLargeMat
