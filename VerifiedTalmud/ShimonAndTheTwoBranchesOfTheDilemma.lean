import VerifiedTalmud.Catalog
/-! 96b:2. Each alternative for the first case excludes effectiveness of the second. The conjunction of the two conditionals determines just the second result. Both possible first outcomes remain compatible with the same second outcome. A function recovering the first from the second for all compatible cases cannot exist. -/
namespace Talmud.ShimonAndTheTwoBranchesOfTheDilemma
open Catalog

def words : List String := ["גמ׳", "תניא", "אמר", "להם", "רבי", "שמעון", "לחכמים", "אם", "ביאה", "ראשונה", "ביאה", "ביאה", "שנייה", "אינה", "ביאה", "ואם", "ביאה", "ראשונה", "אינה", "ביאה", "ביאה", "שנייה", "נמי", "אינה", "ביאה"]

def compatible (first second : Bool) := ((!first) || !second) && (first || !second)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 4 = ["אם", "ביאה", "ראשונה", "ביאה"] ∧
     (words.drop 11).take 4 = ["ביאה", "שנייה", "אינה", "ביאה"] ∧
     (words.drop 20).take 5 = ["ביאה", "שנייה", "נמי", "אינה", "ביאה"]) ∧
    (compatible a b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["ואם", "ביאה", "ראשונה", "אינה", "ביאה"] ∧
     (words.drop 20).take 5 = ["ביאה", "שנייה", "נמי", "אינה", "ביאה"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a b, compatible a b = true → f b = a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true false rfl).symm.trans (h false false rfl); contradiction

end Talmud.ShimonAndTheTwoBranchesOfTheDilemma
