import VerifiedTalmud.Catalog
/-! 30b:3. Model the additional example as allowing bundles even away from the walls. It adds precisely bundles away from the walls to the cases accounted for by proximity alone. Even with bundling status known, the expanded test cannot always identify a wall location. A bundle at the wall and one away yield identical observations. -/
namespace Talmud.YehudahAndTheBundlesAtTheWall
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מאי", "סמוך", "סמוך", "לדפנות", "רב", "מנשיא", "אמר", "אפילו", "תימא", "בשאין", "סמוך", "לדפנות", "כי", "תניא", "ההיא", "באסורייתא"]

def firstReading (byWall : Bool) := byWall
def expanded (byWall bundled : Bool) := byWall || bundled

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (w b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["מאי", "סמוך", "סמוך", "לדפנות"] ∧
     (words.drop 12).take 5 = ["אפילו", "תימא", "בשאין", "סמוך", "לדפנות"] ∧
     (words.drop 20).take 1 = ["באסורייתא"]) ∧
    (expanded w b ≠ firstReading w ↔ b = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 2 = ["סמוך", "לדפנות"] ∧
     (words.drop 14).take 3 = ["בשאין", "סמוך", "לדפנות"] ∧
     (words.drop 20).take 1 = ["באסורייתא"]) ∧
    (¬ ∃ f : Bool → Bool → Bool, ∀ w b, f b (expanded w b) = w) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h false true).symm.trans (h true true); contradiction

end Talmud.YehudahAndTheBundlesAtTheWall
