import VerifiedTalmud.Catalog
/-! 52b:25–26. The first flag marks that death at the hand of Heaven leaves no mark, the second that the Torah sets the two deaths side by side; with both, the court’s death also leaves no mark, which is strangulation. The first flag marks a death without a mark, the second that the Torah assigns burning explicitly to a priest’s daughter; the explicit assignment shows that other adulteresses are not burned, so only strangulation remains. -/
namespace Talmud.DeathWithoutAMark
open Catalog

def paragraph25 : List String := ["רבי", "אומר", "נאמר", "מיתה", "בידי", "שמים", "ונאמר", "מיתה", "בידי", "אדם", "מה", "מיתה", "האמורה", "בידי", "שמים", "מיתה", "שאין", "בה", "רושם", "אף", "מיתה", "האמורה", "בידי", "אדם", "מיתה", "שאין", "בה", "רושם"]
def paragraph26 : List String := ["ואימא", "שריפה", "מדאמר", "רחמנא", "בת", "כהן", "בשריפה", "מכלל", "דהא", "לאו", "בת", "שריפה", "היא"]

def words : List String := paragraph25 ++ paragraph26
abbrev courtDeathNoMark (heavenNoMark analogy : Bool) := heavenNoMark && analogy
abbrev strangledNotBurned (leavesNoMark burningAssignedElsewhere : Bool) := leavesNoMark && burningAssignedElsewhere

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["רבי", "אומר", "נאמר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 9 = ["מה", "מיתה", "האמורה", "בידי", "שמים", "מיתה", "שאין", "בה", "רושם"]) ∧
    (courtDeathNoMark true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 35).take 6 = ["מכלל", "דהא", "לאו", "בת", "שריפה", "היא"]) ∧
    (strangledNotBurned true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DeathWithoutAMark
