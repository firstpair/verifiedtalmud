import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42a:3. Count slaughter as one indivisible permitting unit under Rav Yitzhak bar Avin’s proposal. Vary the total to expose the difficulty. The Sages’ reason remains a question here. -/
namespace Talmud.SlaughterAsOnePermittingAct
open Catalog

def words : List String := ["אמר", "רב", "יצחק", "בר", "אבין", "הכא", "במאי", "עסקינן", "כגון", "שפיגל", "בשחיטה", "דחד", "מתיר", "הוא", "אי", "הכי", "מאי", "טעמא", "דרבנן"]

abbrev partialAct (affected total : Nat) : Prop := 0 < affected ∧ affected < total

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-avin» then decide ((words.drop 1).take 4 = ["רב", "יצחק", "בר", "אבין"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yitzhak-b-avin» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יצחק", "בר", "אבין"] ∧
     (words.drop 8).take 6 = ["כגון", "שפיגל", "בשחיטה", "דחד", "מתיר", "הוא"]) ∧
    (¬ partialAct n 1) := by
  refine ⟨by decide, ?_⟩
  unfold partialAct; omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yitzhak-b-avin» = true ∧
     (words.drop 11).take 8 = ["דחד", "מתיר", "הוא", "אי", "הכי", "מאי", "טעמא", "דרבנן"]) ∧
    (partialAct 1 n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold partialAct; omega

end Talmud.SlaughterAsOnePermittingAct
