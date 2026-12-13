import VerifiedTalmud.Catalog
/-! 32a:7. Read as a necessary condition, Rabbi Eliezer’s statement entails that the continued existence of either heaven or earth presupposes Torah. The conditional by itself does not assert that Torah suffices for both to continue. A logical counterexample distinguishes necessity from sufficiency. -/
namespace Talmud.TorahAndContinuance
open Catalog

def words : List String := ["ופליגא", "דרבי", "אליעזר", "דאמר", "רבי", "אליעזר", "גדולה", "תורה", "שאילמלא", "תורה", "לא", "נתקיימו", "שמים", "וארץ", "שנאמר", "אם", "לא", "בריתי", "יומם", "ולילה", "חקות", "שמים", "וארץ", "לא", "שמתי", "וגו'"]

def claim (torah heavens earth : Bool) := torah = false → heavens = false ∧ earth = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (t h e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 6 = ["שאילמלא", "תורה", "לא", "נתקיימו", "שמים", "וארץ"]) ∧
    (claim t h e ↔ ((h = true ∨ e = true) → t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> cases e <;> simp [claim]

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 10 = ["אם", "לא", "בריתי", "יומם", "ולילה", "חקות", "שמים", "וארץ", "לא", "שמתי"]) ∧
    (claim true false false) := by
  refine ⟨by decide, ?_⟩
  simp [claim]

end Talmud.TorahAndContinuance
