import VerifiedTalmud.Catalog
/-! 26a:26. Limit the domain to the five methods in this teaching. The rent is held fixed in the class subject to this restriction. -/
namespace Talmud.TemporaryStitchesInMourning
open Catalog

def words : List String := ["תנו", "רבנן", "וכולן", "רשאין", "לשוללן", "ולמוללן", "וללוקטן", "ולעשותן", "כמין", "סולמות", "אבל", "לא", "לאחותן"]

inductive Stitch where | tack | hem | gather | ladder | precise deriving DecidableEq
abbrev permitted (s : Stitch) := s ≠ .precise

theorem textualCase (s : Stitch) :
    ((words.drop 3).take 7 = ["רשאין", "לשוללן", "ולמוללן", "וללוקטן", "ולעשותן", "כמין", "סולמות"]) ∧
    (permitted s ↔ (s = .tack ∨ s = .hem ∨ s = .gather ∨ s = .ladder)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 8).take 5 = ["כמין", "סולמות", "אבל", "לא", "לאחותן"]) ∧
    (permitted .ladder ∧ ¬ permitted .precise) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TemporaryStitchesInMourning
