import VerifiedTalmud.Catalog
/-! 66a:14. Compare the two calls to the daughters of Israel by reading the variable name phrase between the same opening and ending. -/
namespace Talmud.ParallelLaments
open Catalog

def first : List String := ["בנות", "ישראל", "על", "ר'", "ישמעאל", "בכינה"]
def second : List String := ["בנות", "ישראל", "על", "שאול", "בכינה"]

def who : List String → Option Person
  | ["ר'","ישמעאל"] => some «rabbi-yishmael-b-elisha»
  | ["שאול"] => some «king-saul»
  | _ => none
def subject (line : List String) := who ((line.drop 3).dropLast)
theorem frame : first.take 3 = second.take 3 ∧ first.getLast? = second.getLast? ∧
    subject first = some «rabbi-yishmael-b-elisha» ∧ subject second = some «king-saul» := by decide
theorem notSame : subject first ≠ subject second ∧ «rabbi-yishmael-b-elisha» ≠ «king-saul» := by decide
theorem varyingLength : first.length = second.length+1 ∧
    subject first = some «rabbi-yishmael-b-elisha» ∧ subject second = some «king-saul» := by decide

end Talmud.ParallelLaments
