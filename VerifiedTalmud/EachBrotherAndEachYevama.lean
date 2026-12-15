import VerifiedTalmud.Catalog
/-! 51a:6. Index brothers and women from zero. Assume all pairs otherwise eligible and test coverage for both forms of act. Count two types of act per pair in the Rabbis’ explanation. This counts potential applications without ordering successive acts. -/
namespace Talmud.EachBrotherAndEachYevama
open Catalog

def words : List String := ["ורבנן", "כל", "חד", "וחד", "תקינו", "ליה", "רבנן", "גט", "ומאמר", "ביבמה"]

abbrev available (brothers women i j : Nat) := i < brothers ∧ j < women
abbrev acts (brothers women : Nat) := 2 * (brothers * women)

theorem textualCase (b w j : Nat) :
    ((words.drop 1).take 9 = ["כל", "חד", "וחד", "תקינו", "ליה", "רבנן", "גט", "ומאמר", "ביבמה"]) ∧
    ((available b w 0 j ∧ available b w 1 j) ↔ 2 ≤ b ∧ j < w) := by
  refine ⟨by decide, ?_⟩
  unfold available
  omega

theorem consequence (b w : Nat) :
    ((words.drop 7).take 3 = ["גט", "ומאמר", "ביבמה"]) ∧
    (acts (b+1) w = acts b w + 2*w) := by
  refine ⟨by decide, ?_⟩
  simp [acts,Nat.add_mul,Nat.mul_add]

end Talmud.EachBrotherAndEachYevama
