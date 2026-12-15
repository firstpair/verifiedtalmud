import VerifiedTalmud.Catalog
/-! 19b:6–7. “Immediately” means Monday, Thursday and Monday: three fast days. Diphtheria brings an alarm only when it kills; Rabbi Shimon ben Elazar adds the locust as well. The flags mark a deadly plague and a locust. -/
namespace Talmud.AlarmsImmediatelyAndForLocusts
open Catalog

def paragraph6 : List String := ["ואיזהו", "מיד", "שלהן", "שני", "וחמישי", "ושני", "ועל", "כולן", "אין", "מתריעין", "עליהן", "אלא", "באפרכיא", "שלהן"]
def paragraph7 : List String := ["ואסכרא", "בזמן", "שיש", "בה", "מיתה", "מתריעין", "עליה", "בזמן", "שאין", "בה", "מיתה", "אין", "מתריעין", "עליה", "ומתריעין", "על", "הגובאי", "בכל", "שהוא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "אף", "על", "החגב"]

def words : List String := paragraph6 ++ paragraph7
abbrev immediateDays : List String := ["Monday","Thursday","Monday"]
abbrev alarm (p : Person) (deadly locust : Bool) : Bool := deadly || (decide (p = «rabbi-shimon-b-elazar») && locust)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 33).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 6 = ["ואיזהו", "מיד", "שלהן", "שני", "וחמישי", "ושני"]) ∧
    (immediateDays.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 33).take 8 = ["רבי", "שמעון", "בן", "אלעזר", "אומר", "אף", "על", "החגב"]) ∧
    (alarm «rabbi-shimon-b-elazar» false l = l ∧ alarm «rabbi-shimon-b-elazar» true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AlarmsImmediatelyAndForLocusts
