import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:1. Use the aligned account of the Philistine king’s oath with Abraham. Count Abimelech himself as zero, then his son and grandson. Test only the explicit list of generations. The opening statement about the oath ending is separate from this enumeration. -/
namespace Talmud.TheGenerationsInAbimelechsOath
open Catalog

def words : List String := ["הוחל", "שבועתו", "של", "אבימלך", "דכתיב", "(בראשית", "כא,", "כג)", "אם", "תשקר", "לי", "ולניני", "ולנכדי"]

abbrev listed (generation : Nat) := generation ∈ [0,1,2]

def inPassage (p : Person) : Bool :=
  if p = «abimelech-of-gerar» then decide ((words.drop 3).take 1 = ["אבימלך"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «abimelech-of-gerar» = true ∧
     (words.drop 1).take 3 = ["שבועתו", "של", "אבימלך"] ∧
     (words.drop 10).take 3 = ["לי", "ולניני", "ולנכדי"]) ∧
    (listed g ↔ g ≤ 2) := by
  refine ⟨by decide, ?_⟩
  simp [listed]; omega

theorem consequence (n : Nat) :
    (inPassage «abimelech-of-gerar» = true ∧
     (words.drop 8).take 5 = ["אם", "תשקר", "לי", "ולניני", "ולנכדי"]) ∧
    (¬ listed (3+n)) := by
  refine ⟨by decide, ?_⟩
  simp [listed] <;> omega

end Talmud.TheGenerationsInAbimelechsOath
