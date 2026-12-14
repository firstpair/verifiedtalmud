import VerifiedTalmud.Catalog
/-! 13b:21–22. Add the four sin offerings and the one guilt offering. Rabbi Meir adds one for carrying out on the Sabbath. The Sages reply that it is of another category. -/
namespace Talmud.OneEatingFiveOfferings
open Catalog

def paragraph21 : List String := ["מתני׳", "יש", "אוכל", "אכילה", "אחת", "וחייבין", "עליה", "ארבעה", "חטאות", "ואשם", "אחד", "טמא", "שאכל", "חלב", "והיה", "נותר", "מן", "המוקדשין", "ביוה\"כ"]
def paragraph22 : List String := ["רבי", "מאיר", "אומר", "אם", "היה", "שבת", "והוציאו", "חייב", "אמרו", "לו", "אינו", "מן", "השם:"]

def words : List String := paragraph21 ++ paragraph22


def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 1 = ["מאיר"]) else
  false

theorem textualCase (c a : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 6 = ["וחייבין", "עליה", "ארבעה", "חטאות", "ואשם", "אחד"]) ∧
    (c = 4 → a = 1 → c + a = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c a : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 5 = ["אם", "היה", "שבת", "והוציאו", "חייב"]) ∧
    (c + a = 5 → c + a + 1 = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneEatingFiveOfferings
