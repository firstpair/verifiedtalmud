import VerifiedTalmud.Catalog
/-! 126b:13. The flag records that the item serves as food for some creature kept by people, here ravens. The first view lists arum among items not moved. The two rulings match the two values of the flag. -/
namespace Talmud.ArumForRavens
open Catalog

def words : List String := ["אבל", "לא", "את", "הטבל", "ולא", "את", "מעשר", "[ראשון]", "שלא", "נטלה", "תרומתו", "ולא", "את", "מעשר", "שני", "והקדש", "שלא", "נפדו", "ולא", "את", "הלוף", "ולא", "את", "החרדל", "ר'", "שמעון", "בן", "גמליאל", "מתיר", "בלוף", "מפני", "שהוא", "מאכל", "עורבין"]

abbrev mayMove (animalFood : Bool) := animalFood

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 25).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 28).take 6 = ["מתיר", "בלוף", "מפני", "שהוא", "מאכל", "עורבין"]) ∧
    (mayMove f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 6 = ["ולא", "את", "הלוף", "ולא", "את", "החרדל"]) ∧
    (mayMove a ≠ mayMove b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ArumForRavens
