import VerifiedTalmud.Catalog
/-! 20b:5–7. The number counts the documents and the flag marks that they are rolled one inside the other. Three rolled together are a roll. Rabbi Ḥiyya teaches three rolled together: the rolling, not a knot, identifies the documents, so unrolled documents are no roll whatever their number. -/
namespace Talmud.RollOfThreeDocuments
open Catalog

def paragraph5 : List String := ["תכריך", "של", "שטרות", "או", "אגודה", "של", "שטרות", "וכו':", "ת\"ר", "כמה", "הוא", "תכריך", "של", "שטרות", "שלשה", "כרוכין", "זה", "בזה", "וכמה", "היא", "אגודה", "של", "שטרות", "שלשה", "קשורין", "זה", "בזה"]
def paragraph6 : List String := ["שמעת", "מינה", "קשר", "סימן"]
def paragraph7 : List String := ["הא", "תני", "רבי", "חייא", "שלשה", "כרוכין", "זה", "בזה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev roll (count : Nat) (rolledTogether : Bool) : Bool := rolledTogether && 3 ≤ count

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 33).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 9).take 5 = ["כמה", "הוא", "תכריך", "של", "שטרות"]) ∧
    (roll 3 true = true ∧ roll 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 31).take 4 = ["הא", "תני", "רבי", "חייא"]) ∧
    (roll n false = false) := by
  refine ⟨by decide, ?_⟩
  simp [roll]

end Talmud.RollOfThreeDocuments
