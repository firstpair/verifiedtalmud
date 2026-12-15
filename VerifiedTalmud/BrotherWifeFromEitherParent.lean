import VerifiedTalmud.Catalog
/-! 55a:7–8. The flags mark that the case concerns his own relatives and that it is a prohibition through betrothal. A brother’s wife has both features, so the analogies to his sister and to his aunt pull apart. The flags mark a paternal and a maternal brother. The verse forbids the wife of a brother from either parent. -/
namespace Talmud.BrotherWifeFromEitherParent
open Catalog

def paragraph7 : List String := ["נראה", "למי", "דומה", "דנין", "קרובי", "עצמו", "מקרובי", "עצמו", "ואל", "תוכיח", "דודתו", "שקרובי", "האב", "או", "כלך", "לדרך", "זו", "דנין", "דבר", "שעל", "ידי", "קדושין", "מדבר", "שעל", "ידי", "קדושין", "ואל", "תוכיח", "אחותו", "שאיסור", "הבא", "מאליו"]
def paragraph8 : List String := ["ת\"ל", "ערות", "אחיך", "היא", "בין", "מן", "האב", "בין", "מן", "האם"]

def words : List String := paragraph7 ++ paragraph8
abbrev undecided (ownRelatives viaBetrothal : Bool) : Bool := ownRelatives && viaBetrothal
abbrev forbiddenWife (paternal maternal : Bool) : Bool := paternal || maternal

theorem textualCase (o b : Bool) :
    ((words.drop 3).take 5 = ["דנין", "קרובי", "עצמו", "מקרובי", "עצמו"]) ∧
    (undecided o b = true ↔ o = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

theorem consequence (p m : Bool) :
    ((words.drop 32).take 4 = ["ת\"ל", "ערות", "אחיך", "היא"]) ∧
    (forbiddenWife p m = true ↔ (p = true ∨ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.BrotherWifeFromEitherParent
