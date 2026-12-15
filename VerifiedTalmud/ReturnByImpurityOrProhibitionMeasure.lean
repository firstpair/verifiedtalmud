import VerifiedTalmud.Catalog
/-! 49b:10. Measure quantities in a common unit. Rabbi Meir adopts the impurity threshold, including equality. Use the olive measure for the prohibition threshold. The interval is empty unless this threshold is smaller. -/
namespace Talmud.ReturnByImpurityOrProhibitionMeasure
open Catalog

def words : List String := ["התם", "בסברא", "פליגי", "ר'", "מאיר", "סבר", "חזרתו", "כטומאתו", "מה", "טומאתו", "בכביצה", "אף", "חזרתו", "בכביצה", "ור'", "יהודה", "סבר", "חזרתו", "כאיסורו", "מה", "איסורו", "בכזית", "אף", "חזרתו", "בכזית:"]

abbrev mustGoBack (threshold amount : Nat) := threshold ≤ amount

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["ור'", "יהודה"]) else
  false

theorem textualCase (egg extra : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["ר'", "מאיר", "סבר", "חזרתו", "כטומאתו"] ∧
     (words.drop 11).take 3 = ["אף", "חזרתו", "בכביצה"]) ∧
    (mustGoBack egg (egg + extra)) := by
  refine ⟨by decide, ?_⟩
  unfold mustGoBack; omega

theorem consequence (olive egg n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 5 = ["ור'", "יהודה", "סבר", "חזרתו", "כאיסורו"] ∧
     (words.drop 22).take 3 = ["אף", "חזרתו", "בכזית:"]) ∧
    ((mustGoBack olive n ∧ ¬ mustGoBack egg n) ↔ olive ≤ n ∧ n < egg) := by
  refine ⟨by decide, ?_⟩
  unfold mustGoBack; omega

end Talmud.ReturnByImpurityOrProhibitionMeasure
