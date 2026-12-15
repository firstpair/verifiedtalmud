import VerifiedTalmud.Catalog
/-! 19b:13. Joshua ben Levi reports Jerusalem’s practice. Counting the first day inclusively, day thirty is twenty-nine days later. Apply the reported rule consecutively to the two Adars. The difference counts elapsed days. -/
namespace Talmud.TwoAdarsInJerusalem
open Catalog

def words : List String := ["העיד", "ר'", "יהושע", "בן", "לוי", "משום", "קהלא", "קדישא", "דירושלים", "על", "שני", "אדרים", "שמקדשין", "אותם", "ביום", "עיבוריהן"]

abbrev nextStart (first : Nat) := first + 29

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 4 = ["ר'", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 12).take 4 = ["שמקדשין", "אותם", "ביום", "עיבוריהן"]) ∧
    (nextStart d - d + 1 = 30) := by
  refine ⟨by decide, ?_⟩
  unfold nextStart; omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 7 = ["על", "שני", "אדרים", "שמקדשין", "אותם", "ביום", "עיבוריהן"]) ∧
    (nextStart (nextStart d) - d = 58) := by
  refine ⟨by decide, ?_⟩
  unfold nextStart; omega

end Talmud.TwoAdarsInJerusalem
