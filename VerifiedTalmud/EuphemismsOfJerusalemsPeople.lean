import VerifiedTalmud.Catalog
/-! 62b:23. The first flag marks crude talk, the second that it is veiled in an innocent question. They were arrogant people who veiled their crudeness in euphemisms. Two: bread that was kneaded, or bread that was not. -/
namespace Talmud.EuphemismsOfJerusalemsPeople
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "אנשי", "ירושלים", "אנשי", "שחץ", "היו", "אדם", "אומר", "לחברו", "במה", "סעדת", "היום", "בפת", "עמילה", "או", "בפת", "שאינה", "עמילה", "ביין", "גורדלי", "או"]

abbrev euphemism (crude veiled : Bool) : Bool := crude && veiled
abbrev choices (kneaded unkneaded : Bool) : Nat := (if kneaded then 1 else 0) + (if unkneaded then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 5 = ["אנשי", "ירושלים", "אנשי", "שחץ", "היו"]) ∧
    (euphemism true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 6 = ["בפת", "עמילה", "או", "בפת", "שאינה", "עמילה"]) ∧
    (n = choices true true → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

end Talmud.EuphemismsOfJerusalemsPeople
