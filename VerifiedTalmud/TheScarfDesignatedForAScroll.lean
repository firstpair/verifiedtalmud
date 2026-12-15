import VerifiedTalmud.Catalog
/-! 48a:4. The pair tracks pressure impurity and the residual contact category respectively, under the reply’s requirement of use. The proposed reading adds wrapping to designation. Compare it with the reading on which designation suffices. -/
namespace Talmud.TheScarfDesignatedForAScroll
open Catalog

def words : List String := ["מיתיבי", "כפה", "שהוא", "טמא", "מדרס", "ונתנתו", "לספר", "טהור", "מן", "המדרס", "אבל", "טמא", "(מגע", "מדרס)", "אימא", "נתנתו", "וכרכתו"]

abbrev changed (requireUse designated wrapped : Bool) := designated && (!requireUse || wrapped)
abbrev impurities (used : Bool) := (!(changed true true used),true)

theorem textualCase (u : Bool) :
    ((words.drop 1).take 9 = ["כפה", "שהוא", "טמא", "מדרס", "ונתנתו", "לספר", "טהור", "מן", "המדרס"] ∧
     (words.drop 10).take 4 = ["אבל", "טמא", "(מגע", "מדרס)"]) ∧
    ((impurities u).2 = true ∧ ((impurities u).1 = false ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (d w : Bool) :
    ((words.drop 14).take 3 = ["אימא", "נתנתו", "וכרכתו"]) ∧
    (changed false d w ≠ changed true d w ↔ d = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.TheScarfDesignatedForAScroll
