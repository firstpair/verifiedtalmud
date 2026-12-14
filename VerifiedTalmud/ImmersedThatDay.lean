import VerifiedTalmud.Catalog
/-! 128a:4–5. Rabbi states one rule for both. The flag marks the one who immersed that day. The Gemara grants that Rabbi makes no distinction and asks if Rabbi Meir might. -/
namespace Talmud.ImmersedThatDay
open Catalog

def paragraph4 : List String := ["תניא", "רבי", "אומר", "אחד", "טבול", "יום", "ואחד", "שאר", "טומאות"]
def paragraph5 : List String := ["ודילמא", "לרבי", "לא", "שני", "ליה", "ולר'", "מאיר", "שני", "ליה"]

def words : List String := paragraph4 ++ paragraph5
abbrev rabiRule (_tevulYom : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 15).take 1 = ["מאיר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 6 = ["אחד", "טבול", "יום", "ואחד", "שאר", "טומאות"]) ∧
    (rabiRule a = rabiRule b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 5 = ["ודילמא", "לרבי", "לא", "שני", "ליה"]) ∧
    (rabiRule t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ImmersedThatDay
