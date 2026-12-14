import VerifiedTalmud.Catalog
/-! 107b:5. A true flag marks a large amount and a false flag a small one. Apply the same rule independently to the nose and the ear. -/
namespace Talmud.MostlyHarmfulSecretions
open Catalog

def words : List String := ["ר'", "יוסי", "בר", "חנינא", "אמר", "זו", "צואה", "דאמר", "מר", "צואת", "החוטם", "וצואת", "האוזן", "רובן", "קשה", "ומיעוטן", "יפה"]

abbrev harmful (much : Bool) := much

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 13).take 4 = ["רובן", "קשה", "ומיעוטן", "יפה"]) ∧
    (harmful m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 9).take 4 = ["צואת", "החוטם", "וצואת", "האוזן"]) ∧
    ((harmful a = false ∧ harmful b = false) ↔ (a || b) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MostlyHarmfulSecretions
