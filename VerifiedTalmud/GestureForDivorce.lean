import VerifiedTalmud.Catalog
/-! 70b:8–9. The flag records that the man signalled and said to write the document. The ruling is raised as a difficulty against Rabbi Yoḥanan. The baraita states the same outcome for these cases when he signalled. -/
namespace Talmud.GestureForDivorce
open Catalog

def paragraph8 : List String := ["ומי", "אמר", "ר'", "יוחנן", "הכי", "והאמר", "רב", "יהודה", "אמר", "שמואל", "שחט", "בו", "שנים", "או", "רוב", "שנים", "ורמז", "ואמר", "כתבו", "גט", "לאשתי", "הרי", "אלו", "יכתבו", "ויתנו"]
def paragraph9 : List String := ["ותניא", "ראוהו", "מגויד", "או", "צלוב", "על", "הצליבה", "ורמז", "ואמר", "כתבו", "גט", "לאשתי", "הרי", "אלו", "יכתבו", "ויתנו"]

def words : List String := paragraph8 ++ paragraph9
abbrev writeAndGive (gestured : Bool) := gestured

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 15 = ["שחט", "בו", "שנים", "או", "רוב", "שנים", "ורמז", "ואמר", "כתבו", "גט", "לאשתי", "הרי", "אלו", "יכתבו", "ויתנו"]) ∧
    (writeAndGive g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 7 = ["ראוהו", "מגויד", "או", "צלוב", "על", "הצליבה", "ורמז"]) ∧
    (writeAndGive a = writeAndGive b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GestureForDivorce
