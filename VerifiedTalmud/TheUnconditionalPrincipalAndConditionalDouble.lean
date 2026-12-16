import VerifiedTalmud.Catalog
/-! 57b:6. In Rav Yosef’s answer compare the unconditional principal with the double-payment claim alone. The latter has no positive minimum across oath states. With the oath condition met, the doubled amount exceeds any positive principal. The cited ranking concerns unconditional exposure. -/
namespace Talmud.TheUnconditionalPrincipalAndConditionalDouble
open Catalog

def words : List String := ["א\"ל", "קסבר", "האי", "תנא", "קרנא", "בלא", "שבועה", "עדיפא", "מכפילא", "בשבועה"]

abbrev double126 (principal : Nat) (sworn : Bool) := if sworn then 2*principal else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 1 = ["א\"ל"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 6 = ["קרנא", "בלא", "שבועה", "עדיפא", "מכפילא", "בשבועה"]) ∧
    (0 < p → double126 p false < p) := by
  refine ⟨by decide, ?_⟩
  simp [double126]

theorem consequence (p : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 2 = ["מכפילא", "בשבועה"]) ∧
    (0 < p → p < double126 p true) := by
  refine ⟨by decide, ?_⟩
  simp [double126]; omega

end Talmud.TheUnconditionalPrincipalAndConditionalDouble
