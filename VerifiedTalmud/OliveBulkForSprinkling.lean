import VerifiedTalmud.Catalog
/-! 79a:5. Measure meat and fat in half olive-bulks, so two units make one olive-bulk. The two halves are not added together. -/
namespace Talmud.OliveBulkForSprinkling
open Catalog

def words : List String := ["רבי", "יהושע", "היא", "דתניא", "רבי", "יהושע", "אומר", "כל", "הזבחים", "שבתורה", "שנשתייר", "מהן", "כזית", "בשר", "או", "כזית", "חלב", "זורק", "את", "הדם", "כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "אין", "זורק", "את", "הדם"]

def sprinkle (meat fat : Nat) : Prop := 2 ≤ meat ∨ 2 ≤ fat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 1 = ["יהושע"]) else
  false

theorem textualCase (f m : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 10 = ["שנשתייר", "מהן", "כזית", "בשר", "או", "כזית", "חלב", "זורק", "את", "הדם"]) ∧
    (sprinkle 2 f ∧ sprinkle m 2) := by
  refine ⟨by decide, ?_⟩
  unfold sprinkle
  omega

theorem consequence (x : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 20).take 10 = ["כחצי", "זית", "בשר", "וכחצי", "זית", "חלב", "אין", "זורק", "את", "הדם"]) ∧
    (¬ sprinkle 1 1) := by
  refine ⟨by decide, ?_⟩
  unfold sprinkle
  omega

end Talmud.OliveBulkForSprinkling
