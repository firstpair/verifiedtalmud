import VerifiedTalmud.Catalog
/-! 45a:4. Read the high mountain, elevated hill and leafy tree as alternative indicators, following the aligned explanation. Test the direction of Rabbi Akiva’s inference. The conditional allows worship even at an unmarked site. -/
namespace Talmud.AkivasLandscapeIndicators
open Catalog

def words : List String := ["אר\"ע", "אני", "אובין", "ואדון", "לפניך", "כל", "מקום", "שאתה", "מוצא", "הר", "גבוה", "וגבעה", "נשאה", "ועץ", "רענן", "דע", "שיש", "שם", "עבודת", "כוכבים:"]

abbrev marked (mountain hill tree : Bool) := mountain || hill || tree
abbrev reading (site worship : Bool) := site = true → worship = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["אר\"ע"]) else
  false

theorem textualCase (m h t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 6 = ["הר", "גבוה", "וגבעה", "נשאה", "ועץ", "רענן"]) ∧
    (marked m h t = false ↔ m = false ∧ h = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 4 = ["כל", "מקום", "שאתה", "מוצא"] ∧
     (words.drop 15).take 5 = ["דע", "שיש", "שם", "עבודת", "כוכבים:"]) ∧
    (reading false true ∧ ¬ reading true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivasLandscapeIndicators
