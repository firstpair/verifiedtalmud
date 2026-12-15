import VerifiedTalmud.Catalog
/-! 47b:17. First flag: he frees his Canaanite slave; second: it is for the sake of a mitzva. Rav Yehuda: it violates a positive mitzva, except for a mitzva. First flag: it is a mitzva of the many (completing a quorum); second: it comes through a transgression. A mitzva of the many overrides. -/
namespace Talmud.RavYehudaOnFreeingASlaveForAMitzva
open Catalog

def words : List String := ["והיכי", "עביד", "הכי", "והאמר", "רב", "יהודה", "כל", "המשחרר", "עבדו", "עובר", "בעשה", "שנאמר", "(ויקרא", "כה,", "מו)", "לעולם", "בהם", "תעבודו", "לדבר", "מצוה", "שאני", "מצוה", "הבאה", "בעבירה", "היא", "מצוה", "דרבים", "שאני"]

abbrev violates (freesSlave forMitzva : Bool) : Bool := freesSlave && !forMitzva
abbrev permitted (mitzvaOfMany viaTransgression : Bool) : Bool := mitzvaOfMany || !viaTransgression

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 5 = ["כל", "המשחרר", "עבדו", "עובר", "בעשה"]) ∧
    (violates true false = true ∧ violates f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 25).take 3 = ["מצוה", "דרבים", "שאני"]) ∧
    (permitted true true = true ∧ permitted false true = false ∧ permitted m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RavYehudaOnFreeingASlaveForAMitzva
