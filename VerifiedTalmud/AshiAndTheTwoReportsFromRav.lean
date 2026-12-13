import VerifiedTalmud.Catalog
/-! 88b:8–9. Interpret “one inferred from the other” as exactly one derivative report. This condition is symmetric and allows either report to be the direct one. Under the one-derivative constraint, fixing the first report fixes the status of the second uniquely. This does not assign the direction of dependence. -/
namespace Talmud.AshiAndTheTwoReportsFromRav
open Catalog

def paragraph8 : List String := ["רב", "אשי", "אומר", "מאי", "לא", "תצא", "דקאמר", "רב", "לא", "תצא", "מהיתירה", "הראשון"]
def paragraph9 : List String := ["הא", "אמרה", "רב", "חדא", "זימנא", "דתנן", "ניסת", "שלא", "ברשות", "מותרת", "לחזור", "לו", "ואמר", "רב", "הונא", "אמר", "רב", "הכי", "הלכתא", "חדא", "מכללא", "דחברתה", "איתמר"]

def words : List String := paragraph8 ++ paragraph9
def inferred (one two : Bool) := one != two

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rav» then decide ((words.drop 6).take 2 = ["דקאמר", "רב"]) else
  if p = «rav-huna» then decide ((words.drop 25).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 8).take 4 = ["לא", "תצא", "מהיתירה", "הראשון"] ∧
     (words.drop 12).take 5 = ["הא", "אמרה", "רב", "חדא", "זימנא"] ∧
     (words.drop 31).take 4 = ["חדא", "מכללא", "דחברתה", "איתמר"]) ∧
    (inferred x y = inferred y x ∧ inferred true false = true ∧ inferred false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 24).take 5 = ["ואמר", "רב", "הונא", "אמר", "רב"] ∧
     (words.drop 31).take 4 = ["חדא", "מכללא", "דחברתה", "איתמר"]) ∧
    (inferred a b = true → inferred a c = true → b = c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.AshiAndTheTwoReportsFromRav
