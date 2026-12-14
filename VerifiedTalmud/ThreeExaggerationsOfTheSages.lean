import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90b:13. The three places are the mound of ashes on the altar (tapuaḥ), the golden vine and the Curtain; one each makes three. The flags mark that the item is one of the three listed and that the statement, taken literally, is impossible. Only then is it exaggerated language rather than a measure. -/
namespace Talmud.ThreeExaggerationsOfTheSages
open Catalog

def words : List String := ["אמר", "ר'", "יצחק", "בר", "נחמני", "אמר", "שמואל", "בשלשה", "מקומות", "דברו", "חכמים", "לשון", "הואי", "אלו", "הן", "תפוח", "גפן", "ופרוכת", "תפוח", "הא", "דאמרן"]

abbrev exaggerations (mound vine curtain : Nat) : Nat := mound + vine + curtain
abbrev hyperbole (listed literallyImpossible : Bool) : Bool := listed && literallyImpossible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-nahmani» then decide ((words.drop 2).take 3 = ["יצחק", "בר", "נחמני"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  false

theorem textualCase (a v c : Nat) :
    (inPassage «rabbi-yitzhak-b-nahmani» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 6 = ["בשלשה", "מקומות", "דברו", "חכמים", "לשון", "הואי"]) ∧
    (a = 1 → v = 1 → c = 1 → exaggerations a v c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold exaggerations
  omega

theorem consequence (l i : Bool) :
    (inPassage «rabbi-yitzhak-b-nahmani» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 3 = ["תפוח", "גפן", "ופרוכת"]) ∧
    (hyperbole l i = true ↔ l = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

end Talmud.ThreeExaggerationsOfTheSages
