import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 70a:3-4. Rav Nahman explains Shmuel’s kettle transaction by the loss of copper value borne by the owners.
MODEL: Separate compensated weight loss from uncompensated wear on the remaining copper. Measure both in common monetary units, keeping rental income separate. Compare adult and orphan cases without extending the permission to interest.
-/
namespace Talmud.CopperResidualLoss
open Catalog

def test (v w : Person) (t p r : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«shmuel-(amora)» ∧ (t=p+r ∧ 0<r)

def attribution3 : List String := ["אמר", "ליה", "ההוא", "דודא", "דבני", "מר", "עוקבא", "דהוה", "בי", "מר", "שמואל", "תקיל", "ויהיב", "ליה", "תקיל", "ושקיל", "ליה", "שקיל", "אגרא", "ושקיל", "פחתא", "אי", "אגרא", "לא", "פחתא", "ואי", "פחתא", "לא", "אגרא"]

def participant (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((attribution3.drop 5).take 2 = ["מר", "עוקבא"]) else
  false

theorem criterion (t p r : Nat) (h : test «rav-nachman-b-yaakov» «shmuel-(amora)» t p r) :
    (participant «mar-ukva» = true) ∧
    (p<t ∧ r=t-p ∧ ¬test «rav-nachman-b-yaakov» «shmuel-(amora)» t t r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«shmuel-(amora)»] at * <;> grind

theorem boundary (t p r k : Nat) (h : test «rav-nachman-b-yaakov» «shmuel-(amora)» t p r) :
    (participant «mar-ukva» = true) ∧
    (test «rav-nachman-b-yaakov» «shmuel-(amora)» t (p+k) (r-k) ↔ k<r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«shmuel-(amora)»] at * <;> grind

end Talmud.CopperResidualLoss
