import VerifiedTalmud.Catalog
/-! 24b:11–12. Count months since the Jubilee and take the year of the teaching as twelve months. This is the reading that suits Shmuel. The reply for Rav denies that the phrase means immediately after the Jubilee. Measuring from any later point s gives no more elapsed time than measuring from the Jubilee j. -/
namespace Talmud.RedemptionAfterJubileeYear
open Catalog

def paragraph11 : List String := ["תא", "שמע", "ולא", "גואלין", "אחר", "היובל", "פחות", "משנה", "בשלמא", "לשמואל", "לא", "גואלין", "לאחר", "יובל", "פחות", "משנה", "אלא", "לרב", "מאי", "אחר", "יובל", "שנה"]
def paragraph12 : List String := ["מי", "סברת", "אחר", "יובל", "ממש", "מאי", "אחר", "יובל"]

def words : List String := paragraph11 ++ paragraph12


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["לשמואל"]) else
  if p = «rav» then decide ((words.drop 16).take 2 = ["אלא", "לרב"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["ולא", "גואלין", "אחר", "היובל", "פחות", "משנה"]) ∧
    (m < 12 → ¬ 12 ≤ m) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (j s t : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 5 = ["מי", "סברת", "אחר", "יובל", "ממש"]) ∧
    (j ≤ s → t - s ≤ t - j) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RedemptionAfterJubileeYear
