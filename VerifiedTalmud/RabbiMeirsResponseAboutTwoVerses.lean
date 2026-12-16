import VerifiedTalmud.Catalog
/-! 35a:6. The proposed difficulty arises on the reading that tefillin are not time-bound. Treating matza and assembly as a pair answers it when such a pair cannot create a precedent. Compare admitting and denying a precedent while keeping the classification of tefillin fixed. The difference matters only on the challenged branch with a paired source. -/
namespace Talmud.RabbiMeirsResponseAboutTwoVerses
open Catalog

def words : List String := ["הניחא", "למ\"ד", "תפילין", "מ\"ע", "שהזמן", "גרמא", "אלא", "למ\"ד", "תפילין", "מ\"ע", "שלא", "הזמן", "גרמא", "מאי", "איכא", "למימר", "מאן", "שמעת", "ליה", "דאמר", "תפילין", "מ\"ע", "שלא", "הזמן", "גרמא", "ר'", "מאיר", "וסבר", "לה", "שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]

abbrev challenge175 (timed paired generalize : Bool) := !timed && (!paired || generalize)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 26).take 1 = ["מאיר"]) else
  false

theorem textualCase (p g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 8 = ["תפילין", "מ\"ע", "שלא", "הזמן", "גרמא", "מאי", "איכא", "למימר"] ∧
     (words.drop 25).take 8 = ["ר'", "מאיר", "וסבר", "לה", "שני", "כתובים", "הבאים", "כאחד"]) ∧
    (challenge175 false p g = false ↔ p = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

theorem consequence (t p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 7 = ["וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]) ∧
    (challenge175 t p true ≠ challenge175 t p false ↔ t = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.RabbiMeirsResponseAboutTwoVerses
