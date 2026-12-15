import VerifiedTalmud.Catalog
/-! 48a:2. For eating damage treat the courtyard as the injured party’s domain with respect to the admitted produce. Lack of permission gives public domain treatment for this category of damage alone. -/
namespace Talmud.PermissionAndEatingInTheCourtyard
open Catalog

def words : List String := ["אמרי", "ברשות", "הויא", "לה", "שן", "ברשות", "הניזק", "ושן", "ברשות", "הניזק", "חייבת", "שלא", "ברשות", "הויא", "לה", "שן", "ברה\"ר", "ושן", "ברשות", "הרבים", "פטורה"]

inductive Domain where | injured | publicSpace deriving DecidableEq
abbrev domain (permission : Bool) := if permission then Domain.injured else .publicSpace
abbrev liable (d : Domain) := d = .injured

theorem textualCase  :
    ((words.drop 1).take 10 = ["ברשות", "הויא", "לה", "שן", "ברשות", "הניזק", "ושן", "ברשות", "הניזק", "חייבת"]) ∧
    (domain true = .injured ∧ liable (domain true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 11).take 10 = ["שלא", "ברשות", "הויא", "לה", "שן", "ברה\"ר", "ושן", "ברשות", "הרבים", "פטורה"]) ∧
    (liable (domain p) ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PermissionAndEatingInTheCourtyard
