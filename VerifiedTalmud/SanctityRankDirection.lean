import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 11b:5. Rav Ashi and Rav Aha son of Rava transmit the same directional reading through different authorities.
MODEL: Use ordinal levels of sanctity for the strictly higher and lower cases. Exclude equality from this inference and consider each comparison independently.
-/
namespace Talmud.SanctityRankDirection
open Catalog

def test (v w : Person) (x y : Nat) := v=«rav-ashi» ∧ w=«rav-aha-b-rava» ∧ (x<y)

def attribution5 : List String := ["רב", "אשי", "מתני", "משמיה", "דרבי", "יוחנן", "ורב", "אחא", "בריה", "דרבא", "מתני", "משמיה", "דרבי", "ינאי", "מאי", "טעמא", "דשמעון", "אחי", "עזריה", "דאמר", "קרא", "(ויקרא", "כב,", "טו)", "ולא", "יחללו", "את", "קדשי", "בני", "ישראל", "את", "אשר", "ירימו", "לה'", "במורם", "מהן", "אין", "מתחללין", "בנמוך", "מהם", "מתחללין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 4).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-yannai» then decide ((attribution5.drop 12).take 2 = ["דרבי", "ינאי"]) else
  if p = «shimon-brother-of-azariah» then decide ((attribution5.drop 16).take 3 = ["דשמעון", "אחי", "עזריה"]) else
  false

theorem criterion (x y z : Nat) (h : test «rav-ashi» «rav-aha-b-rava» x y) (q : test «rav-ashi» «rav-aha-b-rava» y z) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «shimon-brother-of-azariah» = true) ∧
    (test «rav-ashi» «rav-aha-b-rava» x z ∧ ¬test «rav-ashi» «rav-aha-b-rava» z x ∧ x+2≤z) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-ashi»,«rav-aha-b-rava»] at * <;> grind

theorem boundary (x y z : Nat) (h : test «rav-ashi» «rav-aha-b-rava» x z) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «shimon-brother-of-azariah» = true) ∧
    (test «rav-ashi» «rav-aha-b-rava» x y ∨ test «rav-ashi» «rav-aha-b-rava» y z) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-ashi»,«rav-aha-b-rava»] at * <;> grind

end Talmud.SanctityRankDirection
