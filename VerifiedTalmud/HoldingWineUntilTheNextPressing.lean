import VerifiedTalmud.Catalog
/-! 25a:12. Fix a delivery after the season. When the priest declines, the original giver retains the barrel. Model the question to Rav Sheshet after acceptance contrary to the initial rule. The proof he introduces follows later. -/
namespace Talmud.HoldingWineUntilTheNextPressing
open Catalog

def words : List String := ["עברו", "הגיתות", "והבדים", "והביאו", "לו", "חבית", "של", "יין", "לא", "יקבלנה", "הימנו", "אבל", "מניחה", "לגת", "הבאה:", "בעו", "מיניה", "מרב", "ששת", "עבר", "וקיבלה", "מהו", "שיניחנה", "לגת", "הבאה", "אמר", "להו", "תניתוה"]

abbrev mayKeep (accepted extendRule : Bool) := !accepted || extendRule

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 17).take 2 = ["מרב", "ששת"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 3 = ["עברו", "הגיתות", "והבדים"] ∧
     (words.drop 8).take 7 = ["לא", "יקבלנה", "הימנו", "אבל", "מניחה", "לגת", "הבאה:"]) ∧
    (mayKeep false x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 10 = ["בעו", "מיניה", "מרב", "ששת", "עבר", "וקיבלה", "מהו", "שיניחנה", "לגת", "הבאה"]) ∧
    (mayKeep a true ≠ mayKeep a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HoldingWineUntilTheNextPressing
