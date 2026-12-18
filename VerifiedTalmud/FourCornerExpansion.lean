import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 18b:7-9. The comparison of three, four and five corners is challenged by a special textual inclusion.
MODEL: Compare the two readings only for these counts. Do not infer a general rule about excess cloth.
-/
namespace Talmud.FourCornerExpansion
open Catalog

def test (incl : Prop) (n : Nat) := n=4 ∨ incl ∧ n=5

def attribution7 : List String := ["אמר", "ר'", "ירמיה", "מדיפתי", "מרושלין", "שלא", "סילקן", "תנאי", "היא", "דתניא", "(דברים", "כב,", "יב)", "על", "ארבע", "כנפות", "כסותך", "ארבע", "ולא", "שלש", "או", "אינו", "אלא", "ארבע", "ולא", "חמש", "כשהוא", "אומר", "(דברים", "כב,", "יב)", "אשר", "תכסה", "בה", "הרי", "בעלת", "חמש", "אמור", "הא", "מה", "אני", "מקיים", "ארבע", "ארבע", "ולא", "שלש", "ומה", "ראית", "לרבות", "בעלת", "חמש", "ולהוציא", "בעלת", "שלש", "מרבה", "אני", "בעלת", "חמש", "שיש", "בכלל", "חמש", "ארבע", "ומוציא", "אני", "בעלת", "שלש", "שאין", "בכלל", "שלש", "ארבע"]

def participant (p : Person) : Bool :=
  if p = «rav-yirmeyah-of-difti» then decide ((attribution7.drop 1).take 3 = ["ר'", "ירמיה", "מדיפתי"]) else
  false

theorem criterion (n : Nat) :
    (participant «rav-yirmeyah-of-difti» = true) ∧
    (test True n ∧ ¬test False n ↔ n=5) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n : Nat) (h : 3≤n) (q : n≤5) :
    (participant «rav-yirmeyah-of-difti» = true) ∧
    (¬test True n ∧ ¬test False n ↔ n=3) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.FourCornerExpansion
