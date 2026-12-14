import VerifiedTalmud.Catalog
/-! 21a:16. The flag records the ability to add something new to the prayer. They differ exactly in the ability to add something new. -/
namespace Talmud.RepeatPrayerWithNovelty
open Catalog

def words : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "התפלל", "ונכנס", "לביהכ\"נ", "ומצא", "צבור", "שמתפללין", "אם", "יכול", "לחדש", "בה", "דבר", "יחזור", "ויתפלל", "ואם", "לאו", "אל", "יחזור", "ויתפלל"]

abbrev repeats (canAddNew : Bool) := canAddNew

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 11).take 7 = ["אם", "יכול", "לחדש", "בה", "דבר", "יחזור", "ויתפלל"]) ∧
    (repeats n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 5 = ["ואם", "לאו", "אל", "יחזור", "ויתפלל"]) ∧
    (repeats a ≠ repeats b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RepeatPrayerWithNovelty
