import VerifiedTalmud.Catalog
/-! 59b:11. The emperor asks Rabbi Yehoshua ben Hananya to see God. Encode only the ordering assumed in the analogy continued at 60a:1. The numbers model comparative difficulty. The emperor insists. A capacity between the thresholds explains why the inference employed in the reply need not reverse. -/
namespace Talmud.TheEmperorsRequestToSee
open Catalog

def words : List String := ["אמר", "ליה", "קיסר", "לר'", "יהושע", "בן", "חנניה", "בעינא", "דאיחזי", "לאלהיכו", "א\"ל", "לא", "מצית", "חזית", "ליה", "א\"ל", "איברא"]

abbrev visible2133 (capacity threshold : Nat) := threshold ≤ capacity

def inPassage (p : Person) : Bool :=
  if p = «caesar1» then decide ((words.drop 2).take 1 = ["קיסר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 3).take 4 = ["לר'", "יהושע", "בן", "חנניה"]) else
  false

theorem textualCase (c lesser greater : Nat) :
    (inPassage «caesar1» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 7).take 3 = ["בעינא", "דאיחזי", "לאלהיכו"] ∧
     (words.drop 11).take 4 = ["לא", "מצית", "חזית", "ליה"]) ∧
    (lesser ≤ greater → ¬ visible2133 c lesser → ¬ visible2133 c greater) := by
  refine ⟨by decide, ?_⟩
  unfold visible2133; omega

theorem consequence (c lesser greater : Nat) :
    (inPassage «caesar1» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 11).take 6 = ["לא", "מצית", "חזית", "ליה", "א\"ל", "איברא"]) ∧
    ((visible2133 c lesser ∧ ¬ visible2133 c greater) ↔ lesser ≤ c ∧ c < greater) := by
  refine ⟨by decide, ?_⟩
  unfold visible2133; omega

end Talmud.TheEmperorsRequestToSee
