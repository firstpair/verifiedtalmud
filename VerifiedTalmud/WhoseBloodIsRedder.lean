import VerifiedTalmud.Catalog
/-! 74a:20. Let them kill you and do not kill. A none value marks a worth no one can know, so his own life is never shown to be preferable. Who says your blood is redder? Perhaps that man’s is redder. Only a known greater value would decide. -/
namespace Talmud.WhoseBloodIsRedder
open Catalog

def words : List String := ["רוצח", "גופיה", "מנא", "לן", "סברא", "הוא", "דההוא", "דאתא", "לקמיה", "דרבה", "ואמר", "ליה", "אמר", "לי", "מרי", "דוראי", "זיל", "קטליה", "לפלניא", "ואי", "לא", "קטלינא", "לך", "אמר", "ליה", "לקטלוך", "ולא", "תיקטול", "מי", "יימר", "דדמא", "דידך", "סומק", "טפי", "דילמא", "דמא", "דהוא", "גברא", "סומק", "טפי"]

abbrev preferable (mine other : Option Nat) : Bool := match mine, other with
  | some a, some b => decide (a > b)
  | _, _ => false

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 2 = ["לקמיה", "דרבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 25).take 3 = ["לקטלוך", "ולא", "תיקטול"]) ∧
    (preferable none none = false ∧ preferable none (some 1) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 28).take 6 = ["מי", "יימר", "דדמא", "דידך", "סומק", "טפי"]) ∧
    (preferable (some 2) (some 1) = true ∧ preferable (some 1) (some 2) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoseBloodIsRedder
