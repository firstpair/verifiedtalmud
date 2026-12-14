import VerifiedTalmud.Catalog
/-! 98a:8. Use whole cubits in one direction and measure the four-cubit threshold between endpoints. Assume forward movement in two stages. If the first is short, the second need only supply the missing distance. This isolates the endpoint arithmetic of Rava’s example. -/
namespace Talmud.RavaFourCubitEndpoints
open Catalog

def words : List String := ["אי", "הכי", "תוך", "ד'", "אמות", "נמי", "נגזר", "דילמא", "מעייל", "מרה\"ר", "לרה\"י", "וכי", "תימא", "כיון", "דמפסקת", "כרמלית", "לית", "לן", "בה", "והאמר", "רבא", "המעביר", "חפץ", "מתחלת", "ארבע", "לסוף", "ארבע", "והעבירו", "דרך", "עליו", "חייב"]

def spanFour (start finish : Nat) : Prop := start + 4 ≤ finish

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 20).take 1 = ["רבא"]) else
  false

theorem textualCase (a n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 8 = ["והאמר", "רבא", "המעביר", "חפץ", "מתחלת", "ארבע", "לסוף", "ארבע"]) ∧
    (spanFour a (a+n) ↔ 4 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold spanFour
  omega

theorem consequence (s a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 4 = ["והעבירו", "דרך", "עליו", "חייב"]) ∧
    (a < 4 → (spanFour s (s+a+b) ↔ 4-a ≤ b)) := by
  refine ⟨by decide, ?_⟩
  unfold spanFour
  omega

end Talmud.RavaFourCubitEndpoints
