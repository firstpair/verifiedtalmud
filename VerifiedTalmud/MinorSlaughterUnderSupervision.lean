import VerifiedTalmud.Catalog
/-! 42b:1. The first flag marks that the minor knows how to slaughter, the second that an adult stands over him. One who does not know how may not slaughter at all. The flags are as before. Rav Huna adds that one may eat only when an adult stands over the minor while he slaughters. -/
namespace Talmud.MinorSlaughterUnderSupervision
open Catalog

def words : List String := ["היודע", "לשחוט", "אוכלין", "משחיטתו", "אמר", "רב", "הונא", "והוא", "שגדול", "עומד", "על", "גביו"]

abbrev mayEat (knowsHow adultOversees : Bool) := knowsHow && adultOversees

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 4 = ["היודע", "לשחוט", "אוכלין", "משחיטתו"]) ∧
    (mayEat false a = false ∧ mayEat true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 7).take 5 = ["והוא", "שגדול", "עומד", "על", "גביו"]) ∧
    (mayEat true false = false ∧ mayEat k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MinorSlaughterUnderSupervision
