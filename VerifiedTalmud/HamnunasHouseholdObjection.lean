import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 57b:7. Rav Hamnuna raises a question. The argument needs both inclusion of women in the household and application of the justice command to that group. The pronominal reference is to Abraham in Genesis 18:19. Even granting household inclusion, the objection depends on how the duties in the continuation are distributed. -/
namespace Talmud.HamnunasHouseholdObjection
open Catalog

def words : List String := ["מתיב", "רב", "המנונא", "ואשה", "לא", "מפקדה", "והכתיב", "(בראשית", "יח,", "יט)", "כי", "ידעתיו", "למען", "אשר", "יצוה", "וגו'"]

abbrev objection116 (included justice : Bool) := included = true ∧ justice = true

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 11).take 1 = ["ידעתיו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((words.drop 1).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase (i j : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «abraham» = true ∧
     (words.drop 0).take 6 = ["מתיב", "רב", "המנונא", "ואשה", "לא", "מפקדה"]) ∧
    (objection116 i j → i = true ∧ j = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> cases j <;> decide

theorem consequence (j : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((inPassage «abraham» = true ∧
     (words.drop 10).take 6 = ["כי", "ידעתיו", "למען", "אשר", "יצוה", "וגו'"]) ∧
    (objection116 true j ↔ j = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.HamnunasHouseholdObjection
