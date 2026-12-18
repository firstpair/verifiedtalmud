import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WeeklyRecurrence
open Catalog

/- SOURCE: Ketubot 62b:5.
MODELING: Samuel’s recurring Sabbath-eve interval in days. Compare successive weekly dates without attributing the alternative verse gloss to a particular transmitter. -/

def nextDate (p : Person) (first : Nat) (second : Nat) := p=«shmuel-(amora)» ∧ second=first+7

def attribution5 : List String := ["עונה", "של", "תלמידי", "חכמים", "אימת", "אמר", "רב", "יהודה", "אמר", "שמואל", "מע\"ש", "לע\"ש", "(תהלים", "א,", "ג)", "אשר", "פריו", "יתן", "בעתו", "אמר", "רב", "יהודה", "ואיתימא", "רב", "הונא", "ואיתימא", "רב", "נחמן", "זה", "המשמש", "מטתו", "מע\"ש", "לע\"ש"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution5.drop 6).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «rav-huna» then decide ((attribution5.drop 23).take 2 = ["רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution5.drop 26).take 2 = ["רב", "נחמן"]) else
  false

theorem twoIntervals (first : Nat) (second : Nat) (third : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-nachman-b-yaakov» = true) ∧
    (nextDate «shmuel-(amora)» first second → nextDate «shmuel-(amora)» second third → third=first+14) := by
  refine ⟨by decide, ?_⟩
  unfold nextDate at *
  grind

theorem recoverIntermediate (first : Nat) (second : Nat) (third : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-nachman-b-yaakov» = true) ∧
    (nextDate «shmuel-(amora)» first second → nextDate «shmuel-(amora)» second third → 2*second=first+third) := by
  refine ⟨by decide, ?_⟩
  unfold nextDate at *
  grind

end Talmud.WeeklyRecurrence
