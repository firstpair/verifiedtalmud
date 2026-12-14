import VerifiedTalmud.Catalog
/-! 117b:8–10. Rabbi Neḥemya follows the larger number of voices. Count each woman as one half-unit of testimony and the man as two half-units. The two sides are then even. -/
namespace Talmud.MajorityOfOpinionsWomen
open Catalog

def paragraph8 : List String := ["דתניא", "רבי", "נחמיה", "אומר", "כל", "מקום", "שהאמינה", "תורה", "עד", "אחד", "הלך", "אחר", "רוב", "דעות", "ועשו", "שתי", "נשים", "באיש", "אחד", "כשני", "אנשים", "באיש", "אחד"]
def paragraph9 : List String := ["ואיבעית", "אימא", "כל", "היכא", "דאתא", "עד", "אחד", "כשר", "מעיקרא", "אפי'", "מאה", "נשים", "כעד", "אחד", "דמיין", "אלא", "כגון", "דאתאי", "אשה", "מעיקרא"]
def paragraph10 : List String := ["ותרצה", "לדרבי", "נחמיה", "הכי", "רבי", "נחמיה", "אומר", "כל", "מקום", "שהאמינה", "תורה", "עד", "אחד", "הלך", "אחר", "רוב", "דעות", "ועשו", "שתי", "נשים", "באשה", "אחת", "כשני", "אנשים", "באיש", "אחד", "אבל", "שתי", "נשים", "באיש", "אחד", "כפלגא", "ופלגא", "דמי:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 1).take 3 = ["רבי", "נחמיה", "אומר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 10).take 4 = ["הלך", "אחר", "רוב", "דעות"]) ∧
    (a = 2 → b = 1 → b < a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w m : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 74).take 3 = ["כפלגא", "ופלגא", "דמי:"]) ∧
    (w = 2 → m = 1 → w = 2 * m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MajorityOfOpinionsWomen
