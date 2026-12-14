import VerifiedTalmud.Catalog
/-! 140b:7–8. The flags mark a pure bird and pure eggs. Abaye infers the obligation to send the mother away; the Gemara answers that the source may mean a partridge. If either the bird or the eggs are of an impure species, one is exempt. -/
namespace Talmud.DoveOnAnotherNest
open Catalog

def paragraph7 : List String := ["בעי", "ר'", "זירא", "יונה", "על", "ביצי", "תסיל", "מהו", "תסיל", "על", "ביצי", "יונה", "מהו"]
def paragraph8 : List String := ["אמר", "אביי", "ת\"ש", "עוף", "טמא", "רובץ", "על", "ביצי", "עוף", "טהור", "וטהור", "רובץ", "על", "ביצי", "עוף", "טמא", "פטור", "משילוח", "הא", "טהור", "וטהור", "חייב", "דלמא", "בקורא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev obligated (birdPure eggsPure : Bool) := birdPure && eggsPure

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["יונה", "על", "ביצי", "תסיל", "מהו"]) ∧
    (obligated true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (b e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 15 = ["עוף", "טמא", "רובץ", "על", "ביצי", "עוף", "טהור", "וטהור", "רובץ", "על", "ביצי", "עוף", "טמא", "פטור", "משילוח"]) ∧
    (obligated false e = false ∧ obligated b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.DoveOnAnotherNest
