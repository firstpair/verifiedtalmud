import VerifiedTalmud.Catalog
/-! 53a:3. The disagreement is reported under Rabbi Yehuda HaNasi’s position after setting aside Rabbi Elazar son of Rabbi Shimon’s. Measure distance along either side in subunits, with one cubit as the scale. The two readings differ on the positive distances through one cubit. A point on either side that is within the broader measure satisfies both readings exactly at the edge, regardless of the chosen scale. -/
namespace Talmud.TheCornerInElazarsAccount
open Catalog

def words : List String := ["אליבא", "דרבי", "אלעזר", "בר\"ש", "דאמר", "היא", "עצמה", "אינה", "נעשית", "אלא", "בגופה", "של", "קרן", "דכולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "אליבא", "דרבי", "מר", "סבר", "אמה", "אילך", "ואמה", "אילך", "כנגד", "קרן", "הוא", "ומר", "סבר", "כנגד", "חודה", "אין", "טפי", "לא"]

def broad (d scale : Nat) := d ≤ scale
def point (d : Nat) := d = 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 1).take 3 = ["דרבי", "אלעזר", "בר\"ש"]) else
  if p = «rabi» then decide ((words.drop 1).take 1 = ["דרבי"]) else
  false

theorem textualCase (d u : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 23).take 7 = ["אמה", "אילך", "ואמה", "אילך", "כנגד", "קרן", "הוא"] ∧
     (words.drop 32).take 5 = ["כנגד", "חודה", "אין", "טפי", "לא"]) ∧
    ((broad d u ∧ ¬ point d) ↔ 1 ≤ d ∧ d ≤ u) := by
  refine ⟨by decide, ?_⟩
  unfold broad point
  omega

theorem consequence (d u : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 23).take 4 = ["אמה", "אילך", "ואמה", "אילך"] ∧
     (words.drop 32).take 5 = ["כנגד", "חודה", "אין", "טפי", "לא"]) ∧
    ((broad d u ∧ point d) ↔ d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold broad point
  omega

end Talmud.TheCornerInElazarsAccount
