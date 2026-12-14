import VerifiedTalmud.Catalog
/-! 29a:1. The first flag says the rules of nolad apply; the second that the kav is a vessel newly made on the festival. If both hold, burning it should be forbidden. The first flag says he only explains the tannaim’s view; the second that he stated the rule. Explaining the view of others is not his own ruling. -/
namespace Talmud.CarvedKavOnTheFestival
open Catalog

def words : List String := ["נכרי", "שחקק", "קב", "בבקעת", "ישראל", "מסיקה", "ביו\"ט", "ואמאי", "נולד", "הוא", "לדבריהם", "דר\"א", "ור\"ע", "קאמר", "ליה", "וליה", "לא", "סבירא", "ליה"]

abbrev mayBurn (noladForbidden newVessel : Bool) : Bool := !(noladForbidden && newVessel)
abbrev ownView (explainingOthers statedRule : Bool) : Bool := statedRule && !explainingOthers

theorem textualCase (v : Bool) :
    ((words.drop 7).take 3 = ["ואמאי", "נולד", "הוא"]) ∧
    (mayBurn true v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    ((words.drop 13).take 6 = ["קאמר", "ליה", "וליה", "לא", "סבירא", "ליה"]) ∧
    (ownView true s = false ∧ ownView false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CarvedKavOnTheFestival
