import VerifiedTalmud.Catalog
/-! 75a:5–6. Rabbi’s procedure applies oil three times. Let the three amounts sum to the whole measure. Take at least two loaves with equal shares from a positive measure, as the objection of the Rabbis supposes. -/
namespace Talmud.OilForLoavesDivision
open Catalog

def paragraph5 : List String := ["רבי", "אומר", "חלות", "בוללן", "שנאמר", "חלות", "בלולות", "בשמן", "כיצד", "עושה", "נותן", "שמן", "בכלי", "קודם", "לעשייתה", "ונותנה", "ולשה", "ואופה", "ופותתה", "ונותן", "עליה", "שמן", "ובוללה", "וחוזר", "ונותן", "עליה", "שמן", "וקומץ"]
def paragraph6 : List String := ["אי", "אפשר", "דקאמרי", "ליה", "רבנן", "לרבי", "מאי", "היא", "אמר", "רבי", "שמואל", "בר", "רב", "יצחק", "רביעית", "שמן", "היא", "היאך", "מתחלקת", "לכמה", "חלות:"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 38).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase (a b c q : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 10).take 5 = ["נותן", "שמן", "בכלי", "קודם", "לעשייתה"] ∧
     (words.drop 23).take 4 = ["וחוזר", "ונותן", "עליה", "שמן"]) ∧
    (a + b + c = q → a ≤ q ∧ b ≤ q ∧ c ≤ q) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s q : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 42).take 7 = ["רביעית", "שמן", "היא", "היאך", "מתחלקת", "לכמה", "חלות:"]) ∧
    (s + s ≤ q → 0 < q → s < q) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OilForLoavesDivision
