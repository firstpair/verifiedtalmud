import VerifiedTalmud.Catalog
/-! 30b:14. The flags record judging by the strict law and acting beyond its letter. The model does not treat judging by Torah law as a fault in itself, following the correction in the passage. -/
namespace Talmud.BeyondTheLetter
open Catalog

def words : List String := ["אשר", "יעשון", "זו", "לפנים", "משורת", "הדין", "דאמר", "ר'", "יוחנן", "לא", "חרבה", "ירושלים", "אלא", "על", "שדנו", "בה", "דין", "תורה", "אלא", "דיני", "דמגיזתא", "לדיינו", "אלא", "אימא", "שהעמידו", "דיניהם", "על", "דין", "תורה", "ולא", "עבדו", "לפנים", "משורת", "הדין:"]

abbrev faulted (strictLaw beyond : Bool) := strictLaw && !beyond

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 10 = ["שהעמידו", "דיניהם", "על", "דין", "תורה", "ולא", "עבדו", "לפנים", "משורת", "הדין:"]) ∧
    (faulted s b = true ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 4 = ["זו", "לפנים", "משורת", "הדין"]) ∧
    (faulted s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BeyondTheLetter
