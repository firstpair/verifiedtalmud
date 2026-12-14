import VerifiedTalmud.Catalog
/-! 14b:14–15. Five prohibitions of kinship and two of status: married woman and menstruating woman. He adds the mother of the mother-in-law and of the father-in-law; the Rabbis say the three are one name, which takes the two away again. -/
namespace Talmud.MotherInLawSevenOrNine
open Catalog

def paragraph14 : List String := ["מתני׳", "הבא", "על", "חמותו", "חייב", "עליה", "משום", "חמותו", "וכלתו", "ואשת", "אחיו", "ואשת", "אחי", "אביו", "ואחות", "אשתו", "ואשת", "איש", "ונדה", "וכן", "הבא", "על", "אם", "חמיו", "ועל", "אם", "חמותו"]
def paragraph15 : List String := ["רבי", "יוחנן", "בן", "נורי", "אומר", "הבא", "על", "חמותו", "חייב", "עליה", "משום", "חמותו", "ואם", "חמותו", "ואם", "חמיו", "אמרו", "לו", "שלשתן", "שם", "אחד", "הן:"]

def words : List String := paragraph14 ++ paragraph15


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 27).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (kinship status : Nat) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 7).take 12 = ["חמותו", "וכלתו", "ואשת", "אחיו", "ואשת", "אחי", "אביו", "ואחות", "אשתו", "ואשת", "איש", "ונדה"]) ∧
    (kinship = 5 → status = 2 → kinship + status = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (base extra : Nat) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 35).take 8 = ["חייב", "עליה", "משום", "חמותו", "ואם", "חמותו", "ואם", "חמיו"]) ∧
    (base = 7 → extra = 2 → base + extra = 9 ∧ base + extra - 2 = base) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MotherInLawSevenOrNine
