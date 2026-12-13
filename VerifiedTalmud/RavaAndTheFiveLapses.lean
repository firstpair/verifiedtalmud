import VerifiedTalmud.Catalog
/-! 15a:17. Assume each distinct lapse contributes one obligation when there are enough acts. For five acts the difference between the counts in Rava’s example is four. With the two lapse counts held fixed, assigning both parties the smaller count understates the joint total exactly when there is more than one act. -/
namespace Talmud.RavaAndTheFiveLapses
open Catalog

def words : List String := ["אמר", "רבא", "לרב", "נחמן", "מי", "אמרינן", "הואיל", "והוא", "גרם", "להן", "והתניא", "הוא", "בהעלם", "אחת", "והיא", "בה'", "העלמות", "הוא", "אינו", "חייב", "אלא", "אחת", "והיא", "חייבת", "על", "כל", "אחת", "ואחת"]

def charges (events lapses : Nat) := min events lapses

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (events : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 6 = ["הוא", "בהעלם", "אחת", "והיא", "בה'", "העלמות"] ∧
     (words.drop 17).take 5 = ["הוא", "אינו", "חייב", "אלא", "אחת"]) ∧
    (events ≥ 5 → charges events 5 = charges events 1 + 4) := by
  refine ⟨by decide, ?_⟩
  unfold charges
  omega

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 6 = ["והיא", "חייבת", "על", "כל", "אחת", "ואחת"]) ∧
    (2 * charges n 1 < charges n 5 + charges n 1 ↔ 1 < n) := by
  refine ⟨by decide, ?_⟩
  unfold charges
  omega

end Talmud.RavaAndTheFiveLapses
