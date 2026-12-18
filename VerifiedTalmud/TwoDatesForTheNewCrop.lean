import VerifiedTalmud.Catalog
/-! 68a:15. Rav and Shmuel at 68a:13 distinguish the omer offering from dawn on the sixteenth. Assume the offering cannot precede dawn. Restrict the inference to the two settings of the answer to the apparent conflict of verses. -/
namespace Talmud.TwoDatesForTheNewCrop
open Catalog

def words : List String := ["כאן", "בזמן", "שבית", "המקדש", "קיים", "כאן", "בזמן", "שאין", "בית", "המקדש", "קיים"]

def context68ap13 : List String := ["גמ׳", "רב", "ושמואל", "דאמרי", "תרוייהו", "בזמן", "שבית", "המקדש", "קיים", "עומר", "מתיר", "בזמן", "שאין", "בית", "המקדש", "קיים", "האיר", "מזרח", "מתיר"]
abbrev permitted2068 (temple dawn offering : Bool) := if temple then offering else dawn
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context68ap13.drop 1).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context68ap13.drop 2).take 1 = ["ושמואל"]) else
  false

theorem textualCase (d o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["כאן", "בזמן", "שבית", "המקדש", "קיים"] ∧
     (words.drop 5).take 6 = ["כאן", "בזמן", "שאין", "בית", "המקדש", "קיים"]) ∧
    ((o = true → d = true) → (permitted2068 true d o ≠ permitted2068 false d o ↔ d = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

theorem consequence (t d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 11 = ["כאן", "בזמן", "שבית", "המקדש", "קיים", "כאן", "בזמן", "שאין", "בית", "המקדש", "קיים"]) ∧
    (permitted2068 t d false = true ↔ t = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.TwoDatesForTheNewCrop
