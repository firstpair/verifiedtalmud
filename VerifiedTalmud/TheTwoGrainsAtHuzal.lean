import VerifiedTalmud.Catalog
/-! 49b:3. For each porridge the question compares matching bread with bread of the other grain. No preference is asserted. Both cross-pairings are present and neither is a same-grain pairing. -/
namespace Talmud.TheTwoGrainsAtHuzal
open Catalog

def words : List String := ["א\"ר", "חסדא", "דמשאיל", "להון", "להלין", "נקדני", "דהוצל", "הדין", "דייסא", "היכין", "מעלי", "למיכלה", "דחיטי", "בלחמא", "דחיטי", "ודשערי", "בלחמא", "דשערי", "או", "דלמא", "דחיטי", "בדשערי", "ודשערי", "בדחיטי"]

inductive Grain61 where | wheat | barley deriving DecidableEq
open Grain61
abbrev opposite61 : Grain61 → Grain61 | wheat => barley | barley => wheat

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  false

theorem textualCase (p b : Grain61) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 6 = ["דחיטי", "בלחמא", "דחיטי", "ודשערי", "בלחמא", "דשערי"] ∧
     (words.drop 18).take 6 = ["או", "דלמא", "דחיטי", "בדשערי", "ודשערי", "בדחיטי"]) ∧
    (b = p ∨ b = opposite61 p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (p : Grain61) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 20).take 4 = ["דחיטי", "בדשערי", "ודשערי", "בדחיטי"]) ∧
    (opposite61 (opposite61 p) = p ∧ opposite61 p ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheTwoGrainsAtHuzal
