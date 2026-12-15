import VerifiedTalmud.Catalog
/-! 68a:7. Rava: the owner himself is seeking to burn it; would he eat from it? The flags mark seeking to burn the produce and the wish to eat. Rabbi Yehuda, written with an abbreviation, is not named in Lean. Rava; anyone the model marks as resolving them is he. -/
namespace Talmud.RavaOnTheOwnerWhoBurnsIt
open Catalog

def words : List String := ["אלא", "אמר", "רבא", "דר'", "יהודה", "אדר'", "יהודה", "לא", "קשיא", "כדשנינן", "דרבנן", "אדרבנן", "לא", "קשיא", "הוא", "עצמו", "מחזר", "עליו", "לשורפו", "מיכל", "אכיל", "מיניה"]

abbrev wouldEat (seeksToBurn hungry : Bool) : Bool := !seeksToBurn && hungry
abbrev resolved (p : Person) : Bool := decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 8 = ["הוא", "עצמו", "מחזר", "עליו", "לשורפו", "מיכל", "אכיל", "מיניה"]) ∧
    (wouldEat true h = false ∧ wouldEat false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 2 = ["אמר", "רבא"]) ∧
    (∀ p : Person, resolved p = true → p = «rava») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavaOnTheOwnerWhoBurnsIt
