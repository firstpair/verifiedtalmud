import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21b:8–9. Degree one stands for a Torah prohibition and degree two for a secondary relation. The flag marks the father’s paternal brother. The flag records that the corresponding female relative is forbidden by Torah law. -/
namespace Talmud.UnclesWivesSecondary
open Catalog

def paragraph8 : List String := ["אשת", "אחי", "האב", "מן", "האב", "ערוה", "אשת", "אחי", "האב", "מן", "האם", "שניה", "וגזרו", "על", "אשת", "אחי", "האם", "מן", "האב", "משום", "אשת", "אחי", "האב", "מן", "האם", "וטעמא", "מאי", "משום", "דכולהו", "דבי", "דודי", "קרי", "להו"]
def paragraph9 : List String := ["מאי", "תא", "שמע", "דכי", "אתא", "רב", "יהודה", "בר", "שילא", "אמר", "אמרי", "במערבא", "כל", "שבנקבה", "ערוה", "בזכר", "גזרו", "על", "אשתו", "משום", "שניה"]

def words : List String := paragraph8 ++ paragraph9
abbrev degree (paternalBrother : Bool) : Nat := if paternalBrother then 1 else 2
abbrev decreed (femaleForbidden : Bool) := femaleForbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-sheila» then decide ((words.drop 39).take 3 = ["יהודה", "בר", "שילא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-sheila» = true ∧
     (words.drop 0).take 12 = ["אשת", "אחי", "האב", "מן", "האב", "ערוה", "אשת", "אחי", "האב", "מן", "האם", "שניה"]) ∧
    (degree p = 1 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yehudah-b-sheila» = true ∧
     (words.drop 45).take 9 = ["כל", "שבנקבה", "ערוה", "בזכר", "גזרו", "על", "אשתו", "משום", "שניה"]) ∧
    (decreed f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.UnclesWivesSecondary
