import VerifiedTalmud.Catalog
/-! 80a:12–13. The flags mark her own food, her knowledge, and possession conferred on her; the second side of the dilemma is that her own food used without her knowledge fails, whatever the third flag. The questioner and the one who answered are named only in the English. The mother-in-law used her own food (first flag false) and did not confer possession on her daughter-in-law (third flag false); that fails whatever the daughter-in-law knew. -/
namespace Talmud.MotherInLawsEruvWithoutConferral
open Catalog

def paragraph12 : List String := ["בעא", "מיניה", "משל", "חמותה", "עירבה", "ומשום", "דלא", "זיכתה", "לה", "או", "דלמא", "משלה", "עירבה", "ומשום", "דשלא", "מדעתה"]
def paragraph13 : List String := ["אמר", "ליה", "משל", "חמותה", "עירבה", "לה", "ומשום", "דלא", "זיכתה", "לה"]

def words : List String := paragraph12 ++ paragraph13
abbrev eruvValid (fromHerOwnFood withHerKnowledge conferred : Bool) := (fromHerOwnFood && withHerKnowledge) || (!fromHerOwnFood && conferred)

theorem textualCase (c : Bool) :
    ((words.drop 9).take 7 = ["או", "דלמא", "משלה", "עירבה", "ומשום", "דשלא", "מדעתה"]) ∧
    (eruvValid true false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Bool) :
    ((words.drop 18).take 8 = ["משל", "חמותה", "עירבה", "לה", "ומשום", "דלא", "זיכתה", "לה"]) ∧
    (eruvValid false k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MotherInLawsEruvWithoutConferral
