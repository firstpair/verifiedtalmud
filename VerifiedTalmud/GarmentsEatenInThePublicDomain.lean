import VerifiedTalmud.Catalog
/-! 20a:8. The short lemma resumes the garment case. Compare Rav and Shmuel in the following paragraphs. True denotes liability for half the damage in this atypical case. Rav extends the public exemption to the garment case. Shmuel limits that exemption to ordinary eating and retains half damages here. -/
namespace Talmud.GarmentsEatenInThePublicDomain
open Catalog

def words : List String := ["אכלה", "כסות", "וכו'"]

abbrev halfDamage495 (rav privateGround : Bool) := privateGround || !rav

theorem textualCase (r : Bool) :
    ((words.drop 0).take 2 = ["אכלה", "כסות"]) ∧
    (halfDamage495 r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    ((words.drop 2).take 1 = ["וכו'"]) ∧
    (halfDamage495 true p ≠ halfDamage495 false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GarmentsEatenInThePublicDomain
