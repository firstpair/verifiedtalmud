import VerifiedTalmud.Catalog
/-! 82a:1. The introduction on 81b attributes this statement to Shmuel. In the family case the aligned explanation requires affection without improper intent. The test concerns only the stated rationale in this incident. Improper intent defeats this particular defense. -/
namespace Talmud.ThePurposeOfFamilialAffection
open Catalog

def words : List String := ["הכל", "לשם", "שמים:"]

abbrev exception683 (family improper : Bool) := family && !improper

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["הכל", "לשם", "שמים:"]) else
  false

theorem textualCase (f i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["הכל", "לשם", "שמים:"]) ∧
    (exception683 f i = true ↔ f = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases i <;> decide

theorem consequence (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["הכל", "לשם", "שמים:"]) ∧
    (exception683 f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThePurposeOfFamilialAffection
