import VerifiedTalmud.Catalog
/-! 21a:13. The verse says six months. Joab came before King David; the model holds only for that pair. -/
namespace Talmud.JoabSixMonthsInEdom
open Catalog

def words : List String := ["דכתיב", "(מלכים", "א", "יא,", "טז)", "כי", "ששת", "חדשים", "ישב", "שם", "יואב", "וכל", "ישראל", "עד", "הכרית", "כל", "זכר", "באדום", "כי", "אתא", "לקמיה", "דדוד", "אמר", "ליה"]

abbrev months : Nat := 6
abbrev cameBefore (p q : Person) : Bool := decide (p = «yoav» ∧ q = «king-david»)

def inPassage (p : Person) : Bool :=
  if p = «yoav» then decide ((words.drop 10).take 1 = ["יואב"]) else
  if p = «king-david» then decide ((words.drop 21).take 1 = ["דדוד"]) else
  false

theorem textualCase  :
    (inPassage «yoav» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 5).take 6 = ["כי", "ששת", "חדשים", "ישב", "שם", "יואב"]) ∧
    (months = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yoav» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 18).take 4 = ["כי", "אתא", "לקמיה", "דדוד"]) ∧
    (cameBefore «yoav» «king-david» = true ∧ ∀ q : Person, cameBefore «yoav» q = true → q = «king-david») := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro q h
  exact (of_decide_eq_true h).2

end Talmud.JoabSixMonthsInEdom
