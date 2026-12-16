import VerifiedTalmud.Catalog
/-! 97b:1. With a cook available, distinguish a mixture permitted to the person tasting it from one requiring a cook to evaluate it. The next paragraph on 97b specifies the fallback for identical kinds or a potentially prohibited mixture lacking a cook. Assume ordinary tasting is available in the permitted case. -/
namespace Talmud.ChoosingTheTasteTestOrTheRatio
open Catalog

def words : List String := ["ואמור", "רבנן", "בששים", "הלכך", "מין", "בשאינו", "מינו", "דהיתרא", "בטעמא", "דאיסורא", "בקפילא"]

inductive Test164 where | direct | cook | ratio deriving DecidableEq
open Test164
abbrev method164 (same permitted available : Bool) := if same then ratio else if permitted then direct else if available then cook else ratio

theorem textualCase (p : Bool) :
    ((words.drop 4).take 7 = ["מין", "בשאינו", "מינו", "דהיתרא", "בטעמא", "דאיסורא", "בקפילא"]) ∧
    (method164 false p true = (if p then direct else cook)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s p a : Bool) :
    ((words.drop 0).take 3 = ["ואמור", "רבנן", "בששים"]) ∧
    (method164 s p a = ratio ↔ s = true ∨ (p = false ∧ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases a <;> decide

end Talmud.ChoosingTheTasteTestOrTheRatio
