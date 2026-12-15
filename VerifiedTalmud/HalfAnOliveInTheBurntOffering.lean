import VerifiedTalmud.Catalog
/-! 9a:13–14. Counting in half olive-bulks: an olive-bulk (2) of meat or fat remaining is enough; half (1) is not. The burnt offering is wholly burned, so half an olive-bulk of meat and half of fat suffice. -/
namespace Talmud.HalfAnOliveInTheBurntOffering
open Catalog

def paragraph13 : List String := ["דתניא", "ר'", "יהושע", "אומר", "כל", "הזבחים", "שבתורה", "שנשתייר", "מהם", "כזית", "בשר", "או", "כזית", "חלב", "זורק", "הדם", "כחצי", "זית", "בשר", "כחצי", "זית", "חלב", "אינו", "זורק", "את", "הדם"]
def paragraph14 : List String := ["ובעולה", "אפי'", "כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "זורק", "את", "הדם", "מפני", "שבעולה", "כולה", "כליל", "ובמנחה", "אף", "על", "פי", "שכולה", "קיימת", "לא", "יזרוק"]

def words : List String := paragraph13 ++ paragraph14
abbrev sprinkles (burntOffering : Bool) (halfOlives : Nat) : Bool := burntOffering || decide (2 ≤ halfOlives)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 2 = ["ר'", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 7).take 9 = ["שנשתייר", "מהם", "כזית", "בשר", "או", "כזית", "חלב", "זורק", "הדם"]) ∧
    (sprinkles false 2 = true ∧ sprinkles false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 26).take 11 = ["ובעולה", "אפי'", "כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "זורק", "את", "הדם"]) ∧
    (h = 1 → sprinkles true h = true) := by
  refine ⟨by decide, ?_⟩
  intro _
  simp [sprinkles]

end Talmud.HalfAnOliveInTheBurntOffering
