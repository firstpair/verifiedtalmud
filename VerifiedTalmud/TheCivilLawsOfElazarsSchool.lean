import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15a:5. Represent coverage by two predicates on civil laws. Assume equal applicability as in the teaching of Elazar’s school. Apply the same restriction to each side. Within the civil domain a rule applying on just one side refutes equal scope. This result concerns applicability alone. -/
namespace Talmud.TheCivilLawsOfElazarsSchool
open Catalog

def words : List String := ["דבי", "רבי", "אלעזר", "תנא", "(שמות", "כא,", "א)", "ואלה", "המשפטים", "אשר", "תשים", "לפניהם", "השוה", "הכתוב", "אשה", "לאיש", "לכל", "דינין", "שבתורה"]


def equalScope {α : Type} (woman man : α → Prop) := ∀ law, woman law ↔ man law

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-school-civil-law» then decide ((words.drop 0).take 4 = ["דבי", "רבי", "אלעזר", "תנא"]) else
  false

theorem anySubcollection {α : Type} (w m selected : α → Prop) :
    (inPassage «rabbi-elazar-school-civil-law» = true ∧
     (words.drop 0).take 4 = ["דבי", "רבי", "אלעזר", "תנא"] ∧
     (words.drop 12).take 7 = ["השוה", "הכתוב", "אשה", "לאיש", "לכל", "דינין", "שבתורה"]) ∧
    (equalScope w m → equalScope (fun l => w l ∧ selected l) (fun l => m l ∧ selected l)) := by
  refine ⟨by decide, ?_⟩
  intro h l
  exact and_congr (h l) Iff.rfl

theorem counterexample {α : Type} (w m : α → Prop) (l : α) :
    (inPassage «rabbi-elazar-school-civil-law» = true ∧
     (words.drop 12).take 7 = ["השוה", "הכתוב", "אשה", "לאיש", "לכל", "דינין", "שבתורה"]) ∧
    ((w l ∧ ¬m l) ∨ (m l ∧ ¬w l) → ¬equalScope w m) := by
  refine ⟨by decide, ?_⟩
  intro h e
  rcases h with h|h
  · exact h.2 ((e l).mp h.1)
  · exact h.2 ((e l).mpr h.1)

end Talmud.TheCivilLawsOfElazarsSchool
