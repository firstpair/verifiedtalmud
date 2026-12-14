import VerifiedTalmud.Catalog
/-! 38b:3–4. The first flag marks a priest; the second marks one who recites the priestly blessing. The flag marks a priest who ascends the platform; the three commands are “so shall you bless”, “say to them” and “they shall put My name”. -/
namespace Talmud.PriestWhoDoesNotAscendThePlatform
open Catalog

def paragraph3 : List String := ["אמר", "ר'", "יהושע", "בן", "לוי", "מנין", "שהקב\"ה", "מתאוה", "לברכת", "כהנים", "שנאמר", "(במדבר", "ו,", "כז)", "ושמו", "את", "שמי", "על", "בני", "ישראל", "ואני", "אברכם", "ואמר", "רבי", "יהושע", "בן", "לוי", "כל", "כהן", "שמברך", "מתברך", "ושאינו", "מברך", "אין", "מתברך", "שנאמר", "(בראשית", "יב,", "ג)", "ואברכה", "מברכיך"]
def paragraph4 : List String := ["ואמר", "ר'", "יהושע", "בן", "לוי", "כל", "כהן", "שאינו", "עולה", "לדוכן", "עובר", "בשלשה", "עשה", "כה", "תברכו", "אמור", "להם", "ושמו", "את", "שמי"]

def words : List String := paragraph3 ++ paragraph4
abbrev blessed (priest blesses : Bool) : Bool := priest && blesses
abbrev violations (ascends : Bool) (commands : Nat) : Nat := if ascends then 0 else commands

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 1 = ["לוי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 27).take 4 = ["כל", "כהן", "שמברך", "מתברך"]) ∧
    (blessed true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 51).take 3 = ["עובר", "בשלשה", "עשה"]) ∧
    (violations false 3 = 3 ∧ violations true 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestWhoDoesNotAscendThePlatform
