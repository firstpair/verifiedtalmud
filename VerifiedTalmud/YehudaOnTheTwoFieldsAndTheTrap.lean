import VerifiedTalmud.Catalog
/-! 7a:2. Restrict the rule to the two fields in Yehuda’s statement before any qualifications. Treat the hole with a suspended trap as ordinary and the spit method as modified. Assume ordinary permission also allows modification. -/
namespace Talmud.YehudaOnTheTwoFieldsAndTheTrap
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "משדה", "האילן", "כדרכו", "ומשדה", "הלבן", "שלא", "כדרכו:", "תנו", "רבנן", "כיצד", "כדרכו", "חופר", "גומא", "ותולה", "בה", "מצודה", "כיצד", "שלא", "כדרכו", "נועץ", "שפוד", "ומכה", "בקורדום", "ומרדה", "האדמה", "מתחתיה"]

abbrev teacher := «rabbi-yehudah-b-ilai»
abbrev permitted (orchard modified : Bool) := orchard || modified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 10 = ["רבי", "יהודה", "אומר", "משדה", "האילן", "כדרכו", "ומשדה", "הלבן", "שלא", "כדרכו:"]) ∧
    (teacher = «rabbi-yehudah-b-ilai» ∧ permitted o false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 5 = ["חופר", "גומא", "ותולה", "בה", "מצודה"] ∧
     (words.drop 22).take 4 = ["נועץ", "שפוד", "ומכה", "בקורדום"]) ∧
    (permitted o true ≠ permitted o false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.YehudaOnTheTwoFieldsAndTheTrap
