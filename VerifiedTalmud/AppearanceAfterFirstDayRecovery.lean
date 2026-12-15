import VerifiedTalmud.Catalog
/-! 2b:8–11. Assume no appearance yet. Compare independent festival days with days that only make up an obligation existing on day one. Track successive proposed readings of everyone. The final candidate is needed when both earlier additions are unavailable. -/
namespace Talmud.AppearanceAfterFirstDayRecovery
open Catalog

def paragraph8 : List String := ["הכל", "חייבין", "בראייה", "לאיתויי", "מאי", "לאיתויי", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין"]
def paragraph9 : List String := ["ולרבינא", "דאמר", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "פטור", "מן", "הראייה", "לאיתויי", "חיגר", "ביום", "ראשון", "ונתפשט", "ביום", "שני"]
def paragraph10 : List String := ["הניחא", "למאן", "דאמר", "כולן", "תשלומין", "זה", "לזה", "אלא", "למ\"ד", "כולן", "תשלומין", "לראשון", "לאיתויי", "מאי"]
def paragraph11 : List String := ["לאיתויי", "סומא", "באחת", "מעיניו", "ודלא", "כי", "האי", "תנא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev secondDay (independent firstAble nowAble : Bool) := nowAble && (independent || firstAble)
inductive Addition where | halfFree | recovered | oneEye deriving DecidableEq
open Addition
abbrev candidate (exempt independent : Bool) := if !exempt then halfFree else if independent then recovered else oneEye

theorem textualCase (f n : Bool) :
    ((words.drop 24).take 6 = ["חיגר", "ביום", "ראשון", "ונתפשט", "ביום", "שני"] ∧
     (words.drop 33).take 4 = ["כולן", "תשלומין", "זה", "לזה"] ∧
     (words.drop 39).take 3 = ["כולן", "תשלומין", "לראשון"]) ∧
    (secondDay true f n ≠ secondDay false f n ↔ f = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence (e i : Bool) :
    ((words.drop 6).take 6 = ["מי", "שחציו", "עבד", "וחציו", "בן", "חורין"] ∧
     (words.drop 20).take 3 = ["פטור", "מן", "הראייה"] ∧
     (words.drop 44).take 4 = ["לאיתויי", "סומא", "באחת", "מעיניו"]) ∧
    (candidate e i = oneEye ↔ e = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.AppearanceAfterFirstDayRecovery
