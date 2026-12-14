import VerifiedTalmud.Catalog
/-! 43b:3–4. Let m be the measure Shmuel requires and x an amount, both positive counts in one unit. The rule of any amount needs only a positive x. Rabbi Natan’s rule in Rabbi Yishmael’s name needs x to reach m, and it was not accepted. -/
namespace Talmud.DischargeMeasureDispute
open Catalog

def paragraph3 : List String := ["ומטמאין", "בכל", "שהן", "אמר", "שמואל", "זב", "צריך", "כחתימת", "פי", "האמה", "שנאמר", "(ויקרא", "טו,", "ג)", "או", "החתים", "בשרו", "מזובו"]
def paragraph4 : List String := ["והאנן", "תנן", "מטמאין", "בכל", "שהן", "הוא", "דאמר", "כרבי", "נתן", "דתניא", "רבי", "נתן", "אומר", "משום", "רבי", "ישמעאל", "זב", "צריך", "כחתימת", "פי", "האמה", "ולא", "הודו", "לו"]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 28).take 3 = ["רבי", "נתן", "אומר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 33).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (m x : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 3 = ["ומטמאין", "בכל", "שהן"] ∧
     (words.drop 5).take 5 = ["זב", "צריך", "כחתימת", "פי", "האמה"]) ∧
    (0 < m → x < m → ¬ (m ≤ x)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m x : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 28).take 14 = ["רבי", "נתן", "אומר", "משום", "רבי", "ישמעאל", "זב", "צריך", "כחתימת", "פי", "האמה", "ולא", "הודו", "לו"]) ∧
    (0 < x → x < m → (0 < x ∧ ¬ (m ≤ x))) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DischargeMeasureDispute
