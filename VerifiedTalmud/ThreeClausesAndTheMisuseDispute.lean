import VerifiedTalmud.Catalog
/-! 66b:11–14. The first and last concern pinching. The middle concerns squeezing. Fix the lower location, procedure and intent of a sin offering. The correctly offered sin offering is exempt. For an original burnt offering Rabbi Eliezer imposes liability and Rabbi Yehoshua exempts. -/
namespace Talmud.ThreeClausesAndTheMisuseDispute
open Catalog

def paragraph11 : List String := ["ואלא", "במליקה", "רישא", "וסיפא", "במליקה", "ומציעתא", "במיצוי"]
def paragraph12 : List String := ["אין", "רישא", "וסיפא", "במליקה", "ומציעתא", "במיצוי:"]
def paragraph13 : List String := ["מתני׳", "וכולן", "אין", "מטמאין", "בבית", "הבליעה", "ומועלים", "בהן", "חוץ", "מחטאת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת"]
def paragraph14 : List String := ["עולת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת", "ר\"א", "אומר", "מועלים", "בה", "ר'", "יהושע", "אומר", "אין", "מועלים", "בה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev stage315 (middle : Bool) := if middle then "squeezing" else "pinching"
abbrev misuse315 (burnt eliezer : Bool) := burnt && eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 38).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 42).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 7).take 6 = ["אין", "רישא", "וסיפא", "במליקה", "ומציעתא", "במיצוי:"]) ∧
    (stage315 false = "pinching" ∧ stage315 true = "squeezing") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 21).take 9 = ["חוץ", "מחטאת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת"] ∧
     (words.drop 30).take 8 = ["עולת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת"] ∧
     (words.drop 38).take 10 = ["ר\"א", "אומר", "מועלים", "בה", "ר'", "יהושע", "אומר", "אין", "מועלים", "בה"]) ∧
    (misuse315 b true ≠ misuse315 b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ThreeClausesAndTheMisuseDispute
