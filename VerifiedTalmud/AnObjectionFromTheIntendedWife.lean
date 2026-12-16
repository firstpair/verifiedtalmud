import VerifiedTalmud.Catalog
/-! 13a:21. The objection to Rabbi Aḥai bar Yoshiya starts with a document written for the original wife. The numbers identify persons. The example continues on 13b. Identity is distinct from a shared name. No inference about the sota scroll is assumed. -/
namespace Talmud.AnObjectionFromTheIntendedWife
open Catalog

def words : List String := ["ולית", "ליה", "לרבי", "אחי", "בר", "יאשיה", "הא", "דתנן", "כתב", "[גט]", "לגרש", "את", "אשתו"]

abbrev addressed177 (intended actual : Nat) := intended = actual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-achai-b-yoshiah» then decide ((words.drop 2).take 4 = ["לרבי", "אחי", "בר", "יאשיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 0).take 13 = ["ולית", "ליה", "לרבי", "אחי", "בר", "יאשיה", "הא", "דתנן", "כתב", "[גט]", "לגרש", "את", "אשתו"]) ∧
    (∀ w, addressed177 w w) := by
  refine ⟨by decide, ?_⟩
  intro w; rfl

theorem consequence  :
    (inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 8).take 5 = ["כתב", "[גט]", "לגרש", "את", "אשתו"]) ∧
    (∀ w v, w ≠ v → ¬ addressed177 w v) := by
  refine ⟨by decide, ?_⟩
  intro w v h; exact h

end Talmud.AnObjectionFromTheIntendedWife
