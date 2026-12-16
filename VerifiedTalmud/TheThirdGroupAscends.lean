import VerifiedTalmud.Catalog
/-! 17a:1. The passage describes the group undergoing refinement. A cry precedes the ascent. The descent precedes a return. Omitting the intermediate cry preserves that order. -/
namespace Talmud.TheThirdGroupAscends
open Catalog

def words : List String := ["ומצפצפין", "ועולין", "שנאמר", "(זכריה", "יג,", "ט)", "והבאתי", "את", "השלישית", "באש", "וצרפתים", "כצרוף", "את", "הכסף", "ובחנתים", "כבחון", "את", "הזהב", "הוא", "יקרא", "בשמי", "ואני", "אענה", "אותו", "ועליהם", "אמרה", "חנה", "(שמואל", "א", "ב,", "ו)", "ה'", "ממית", "ומחי'", "מוריד", "שאול", "ויעל"]

abbrev journey203 (down cry up : Nat) := down < cry ∧ cry < up

def inPassage (p : Person) : Bool :=
  if p = «hannah» then decide ((words.drop 26).take 1 = ["חנה"]) else
  false

theorem textualCase (d c u : Nat) :
    (inPassage «hannah» = true ∧
     (words.drop 0).take 2 = ["ומצפצפין", "ועולין"] ∧
     (words.drop 18).take 6 = ["הוא", "יקרא", "בשמי", "ואני", "אענה", "אותו"]) ∧
    (journey203 d c u → c + 1 ≤ u) := by
  refine ⟨by decide, ?_⟩
  unfold journey203
  omega

theorem consequence (d c u : Nat) :
    (inPassage «hannah» = true ∧
     (words.drop 24).take 3 = ["ועליהם", "אמרה", "חנה"] ∧
     (words.drop 34).take 3 = ["מוריד", "שאול", "ויעל"]) ∧
    (journey203 d c u → d < u) := by
  refine ⟨by decide, ?_⟩
  unfold journey203
  omega

end Talmud.TheThirdGroupAscends
