import VerifiedTalmud.Catalog
/-! 119b:13. The proposed support for Shmuel takes an olive-bulk of matza as the minimum and requires that it come last. The rejection on 120a allows the teaching to emphasize the harder case of eating after the cakes. Two tests agree on the explicit example but differ about eating matza first. -/
namespace Talmud.TheProposedProofFromTheLastMatza
open Catalog

def words : List String := ["נימא", "מסייע", "ליה", "הסופגנין", "והדובשנין", "והאיסקריטין", "אדם", "ממלא", "כריסו", "מהן", "ובלבד", "שיאכל", "כזית", "מצה", "באחרונה", "באחרונה", "אין"]

abbrev strict797 (portion last : Bool) := portion && last

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["נימא", "מסייע", "ליה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 12 = ["הסופגנין", "והדובשנין", "והאיסקריטין", "אדם", "ממלא", "כריסו", "מהן", "ובלבד", "שיאכל", "כזית", "מצה", "באחרונה"]) ∧
    (strict797 p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 2 = ["באחרונה", "אין"]) ∧
    (∃ f : Bool → Bool → Bool, f true true = strict797 true true ∧ f true false ≠ strict797 true false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun p _ => p, by decide⟩

end Talmud.TheProposedProofFromTheLastMatza
