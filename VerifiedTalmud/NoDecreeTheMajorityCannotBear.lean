import VerifiedTalmud.Catalog
/-! 60b:19. The first flag marks that most of the public can bear the decree, the second that the decree is fitting. Abstaining from meat and wine would be fitting. A decree is not imposed on the public unless most of it can bear it, however fitting it is. -/
namespace Talmud.NoDecreeTheMajorityCannotBear
open Catalog

def words : List String := ["תניא", "אמר", "ר'", "ישמעאל", "בן", "אלישע", "מיום", "שחרב", "בית", "המקדש", "דין", "הוא", "שנגזור", "על", "עצמנו", "שלא", "לאכול", "בשר", "ולא", "לשתות", "יין", "אלא", "אין", "גוזרין", "גזרה", "על", "הצבור", "אא\"כ", "רוב", "צבור", "יכולין", "לעמוד", "בה"]

abbrev decreeValid (majorityCanBear fitting : Bool) : Bool := majorityCanBear && fitting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 4 = ["ר'", "ישמעאל", "בן", "אלישע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 8 = ["דין", "הוא", "שנגזור", "על", "עצמנו", "שלא", "לאכול", "בשר"]) ∧
    (decreeValid true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 5 = ["אין", "גוזרין", "גזרה", "על", "הצבור"]) ∧
    (decreeValid false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NoDecreeTheMajorityCannotBear
