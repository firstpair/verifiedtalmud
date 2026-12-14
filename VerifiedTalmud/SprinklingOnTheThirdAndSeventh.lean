import VerifiedTalmud.Catalog
/-! 25a:15–16. The days are numbered from the impurity. He is sprinkled on the third and the seventh day only. The first flag says the view is Rabbi’s, the second that the words attach to the sprinkling. Rabbi attaches them to the sprinkling, the Rabbis to the immersion on the seventh day. -/
namespace Talmud.SprinklingOnTheThirdAndSeventh
open Catalog

def paragraph15 : List String := ["ותרוייהו", "בהאי", "קרא", "קמיפלגי", "(במדבר", "יט,", "יט)", "והזה", "הטהור", "על", "הטמא", "וגו'", "רבי", "סבר", "והזה", "הטהור", "על", "הטמא", "ביום", "השלישי", "וביום", "השביעי", "וחטאו"]
def paragraph16 : List String := ["רבנן", "סברי", "וחטאו", "ביום", "השביעי", "וכבס", "בגדיו", "ורחץ", "במים"]

def words : List String := paragraph15 ++ paragraph16
abbrev sprinklingDay (day : Nat) : Bool := day == 3 || day == 7
abbrev purifyAttaches (rabbiView toSprinkling : Bool) : Bool := rabbiView == toSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 12).take 2 = ["רבי", "סבר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 9 = ["והזה", "הטהור", "על", "הטמא", "ביום", "השלישי", "וביום", "השביעי", "וחטאו"]) ∧
    (sprinklingDay 3 = true ∧ sprinklingDay 7 = true ∧ sprinklingDay 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 23).take 9 = ["רבנן", "סברי", "וחטאו", "ביום", "השביעי", "וכבס", "בגדיו", "ורחץ", "במים"]) ∧
    (purifyAttaches a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SprinklingOnTheThirdAndSeventh
