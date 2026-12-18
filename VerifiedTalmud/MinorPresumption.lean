import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MinorPresumption
open Catalog

/- SOURCE: Bava Metzia 39a:10–12.
MODELING: Reconstruct Rava’s inference from Huna’s exclusion of relatives. Make explicit the assumption that an outsider could not safely be appointed if ordinary possession created presumptive title against a minor. -/

def logic (p : Person) (outsider risk screened : Prop) :=
 p=rava ∧ outsider ∧ (risk → ¬outsider ∨ screened)

def attribution10 : List String := ["אמר", "רב", "הונא", "אין", "מורידין", "קטן", "לנכסי", "שבוי", "ולא", "קרוב", "לנכסי", "קטן", "ולא", "קרוב", "מחמת", "קרוב", "לנכסי", "קטן"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution10.drop 0).take 4 = ["אמר", "רב", "הונא", "אין"]) else
  false

theorem infer (r : Prop) (h : logic rava True r False) : (participant «rav-huna» = true) ∧
    (¬r) := by
  refine ⟨by decide, ?_⟩
  unfold logic at *
  grind

theorem openCase (r : Prop) : (participant «rav-huna» = true) ∧
    (logic rava True r True) := by
  refine ⟨by decide, ?_⟩
  unfold logic at *
  grind

end Talmud.MinorPresumption
