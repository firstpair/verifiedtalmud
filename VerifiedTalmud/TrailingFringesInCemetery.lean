import VerifiedTalmud.Catalog
/-! 18a:13. The flags record walking in a cemetery and fringes trailing on the graves. The request to lift them concerns only the trailing blue thread of Rabbi Yonatan. -/
namespace Talmud.TrailingFringesInCemetery
open Catalog

def words : List String := ["רבי", "חייא", "ורבי", "יונתן", "הוו", "שקלי", "ואזלי", "בבית", "הקברות", "הוה", "קשדיא", "תכלתא", "דרבי", "יונתן", "אמר", "ליה", "רבי", "חייא", "דלייה", "כדי", "שלא", "יאמרו", "למחר", "באין", "אצלנו", "ועכשיו", "מחרפין", "אותנו"]

abbrev liftRequired (inCemetery trailing : Bool) := inCemetery && trailing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 1 = ["חייא"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 3).take 1 = ["יונתן"]) else
  false

theorem textualCase (c t : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 4).take 5 = ["הוו", "שקלי", "ואזלי", "בבית", "הקברות"]) ∧
    (liftRequired c t = true ↔ c = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 18).take 1 = ["דלייה"]) ∧
    (liftRequired c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TrailingFringesInCemetery
