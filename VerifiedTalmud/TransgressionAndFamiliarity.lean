import VerifiedTalmud.Catalog
/-! 40a:15. Ulla invokes Rav Huna. Counting occurrences, perceived and actual permission diverge from the second occurrence onward in the corrected reading. Exactly one transition from a first to a repeated act changes its appearance, while the underlying prohibition stays fixed. -/
namespace Talmud.TransgressionAndFamiliarity
open Catalog

def words : List String := ["עולא", "אמר", "כדרב", "הונא", "דאמר", "רב", "הונא", "כיון", "שעבר", "אדם", "עבירה", "ושנה", "בה", "הותרה", "לו", "הותרה", "לו", "סלקא", "דעתך", "אלא", "נעשית", "לו", "כהיתר"]

def seemsAllowed (n : Nat) := 2 ≤ n
def allowed (_n : Nat) := False

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 7).take 6 = ["כיון", "שעבר", "אדם", "עבירה", "ושנה", "בה"] ∧
     (words.drop 19).take 4 = ["אלא", "נעשית", "לו", "כהיתר"]) ∧
    ((seemsAllowed n ∧ ¬allowed n) ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [seemsAllowed, allowed]

theorem consequence (n : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 13).take 10 = ["הותרה", "לו", "הותרה", "לו", "סלקא", "דעתך", "אלא", "נעשית", "לו", "כהיתר"]) ∧
    ((¬seemsAllowed n ∧ seemsAllowed (n+1)) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold seemsAllowed
  omega

end Talmud.TransgressionAndFamiliarity
