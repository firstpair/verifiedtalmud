import VerifiedTalmud.Catalog
/-! 20b:12. For teruma of uncertain purity, the position under examination allows indirect causation. Rabbi Yehoshua is the authority being questioned. The question contrasts causing impurity indirectly with acting by hand. This records the premise before the resolution. -/
namespace Talmud.ElazarTerumaQuestion
open Catalog

def words : List String := ["ר'", "אלעזר", "רמי", "תרומה", "אתרומה", "ומשני", "מי", "אמר", "ר'", "יהושע", "גרמא", "אין", "בידים", "לא"]

inductive Mode where
  | indirect
  | direct
def permittedInQuestion : Mode → Bool
  | .indirect => true
  | .direct => false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["ר'", "אלעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 2).take 4 = ["רמי", "תרומה", "אתרומה", "ומשני"] ∧
     (words.drop 6).take 6 = ["מי", "אמר", "ר'", "יהושע", "גרמא", "אין"]) ∧
    (permittedInQuestion .indirect = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Mode) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 2 = ["בידים", "לא"]) ∧
    (permittedInQuestion x = false ↔ x = .direct) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [permittedInQuestion]

end Talmud.ElazarTerumaQuestion
