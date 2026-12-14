import VerifiedTalmud.Catalog
/-! 38b:3. The first flag marks a wild animal, the second a person who appears to it like an animal. The verse speaks of one who is likened to the beasts; a person who keeps his human image is not overpowered. -/
namespace Talmud.WildBeastOverOneWhoSeemsABeast
open Catalog

def words : List String := ["אמר", "רמי", "בר", "חמא", "אין", "חיה", "רעה", "שולטת", "באדם", "אלא", "אם", "כן", "נדמה", "לו", "כבהמה", "שנאמר", "(תהלים", "מט,", "יג)", "נמשל", "כבהמות", "נדמו:"]

abbrev dominates (wild seemsAnimal : Bool) : Bool := wild && seemsAnimal

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 1).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 11 = ["אין", "חיה", "רעה", "שולטת", "באדם", "אלא", "אם", "כן", "נדמה", "לו", "כבהמה"]) ∧
    (dominates true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 19).take 2 = ["נמשל", "כבהמות"]) ∧
    (dominates true false = false ∧ dominates false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WildBeastOverOneWhoSeemsABeast
