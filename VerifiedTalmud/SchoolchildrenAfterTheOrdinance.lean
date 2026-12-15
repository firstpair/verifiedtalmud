import VerifiedTalmud.Catalog
/-! 21a:1. Model the later clause for schoolchildren from the time of Yehoshua ben Gamla’s ordinance onward. Restrict this reading to schoolchildren. No decision about a different rule for other visitors is implied. -/
namespace Talmud.SchoolchildrenAfterTheOrdinance
open Catalog

def words : List String := ["סיפא", "אתאן", "לתינוקות", "של", "בית", "רבן", "ומתקנת", "יהושע", "בן", "גמלא", "ואילך"]

abbrev covered (pupils : Bool) (time enactment : Nat) := pupils = true ∧ enactment ≤ time

def inPassage (p : Person) : Bool :=
  if p = «yehoshua-b-gamla» then decide ((words.drop 7).take 3 = ["יהושע", "בן", "גמלא"]) else
  false

theorem textualCase (t u e : Nat) :
    (inPassage «yehoshua-b-gamla» = true ∧
     (words.drop 2).take 9 = ["לתינוקות", "של", "בית", "רבן", "ומתקנת", "יהושע", "בן", "גמלא", "ואילך"]) ∧
    (covered true t e → t ≤ u → covered true u e) := by
  refine ⟨by decide, ?_⟩
  simp [covered]; omega

theorem consequence (t e : Nat) :
    (inPassage «yehoshua-b-gamla» = true ∧
     (words.drop 0).take 6 = ["סיפא", "אתאן", "לתינוקות", "של", "בית", "רבן"] ∧
     (words.drop 10).take 1 = ["ואילך"]) ∧
    (covered true e e ∧ ¬ covered false t e) := by
  refine ⟨by decide, ?_⟩
  simp [covered]

end Talmud.SchoolchildrenAfterTheOrdinance
