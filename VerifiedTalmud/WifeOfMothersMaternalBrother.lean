import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21b:11–12. Rav Yehuda bar Sheila’s rule is taken to add the wife of the mother’s maternal brother. The flag marks that the female counterpart is forbidden by Torah law. The Gemara distinguishes the permitted cases, which need two betrothals to create the tie, from this one, which needs one. -/
namespace Talmud.WifeOfMothersMaternalBrother
open Catalog

def paragraph11 : List String := ["והא", "דרב", "יהודה", "בר", "שילא", "לאיתויי", "מאי", "לאו", "לאיתויי", "אשת", "אחי", "האם", "מן", "האם", "דכל", "שבנקבה", "ערוה", "בזכר", "גזרו", "אשתו", "משום", "שניה"]
def paragraph12 : List String := ["מאי", "שנא", "הני", "ומאי", "שנא", "הא", "הא", "בחד", "קידושין", "מקרב", "לה", "הני", "עד", "דאיכא", "תרי", "קידושין", "לא", "מקרב", "להו"]

def words : List String := paragraph11 ++ paragraph12
abbrev decreed (femaleCounterpartForbidden : Bool) (betrothals : Nat) := femaleCounterpartForbidden && decide (betrothals = 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-sheila» then decide ((words.drop 2).take 3 = ["יהודה", "בר", "שילא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-sheila» = true ∧
     (words.drop 14).take 8 = ["דכל", "שבנקבה", "ערוה", "בזכר", "גזרו", "אשתו", "משום", "שניה"]) ∧
    (decreed f 1 = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-sheila» = true ∧
     (words.drop 33).take 8 = ["הני", "עד", "דאיכא", "תרי", "קידושין", "לא", "מקרב", "להו"]) ∧
    (decreed true 2 = false ∧ decreed true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WifeOfMothersMaternalBrother
