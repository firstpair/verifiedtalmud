import VerifiedTalmud.Catalog
/-! 48b:22–23. The animal must be in the north and the one who collects the blood too, but not the one who slaughters. The flags mark the animal and the receiver. The Gemara cites a derivation of Rabbi Aḥiyya (רבי אחיא), who has no catalog entry, so the module is unnamed. This tanna learns nothing from “take” versus “and he shall take”, so he derives the receiver from “it”. The flags mark a derivation from “it” and one from “and he shall take”. -/
namespace Talmud.ReceiverStandsInTheNorth
open Catalog

def paragraph22 : List String := ["לעולם", "כדאמרן", "מעיקרא", "אותו", "בצפון", "ואין", "שוחט", "בצפון", "ודקשיא", "לך", "מדרבי", "אחיא", "נפקא", "לן", "לאו", "למעוטי", "שוחט", "בצפון", "אלא", "אין", "שוחט", "בצפון", "אבל", "מקבל", "בצפון"]
def paragraph23 : List String := ["מקבל", "מלקח", "ולקח", "נפקא", "לקח", "ולקח", "לא", "משמע", "ליה"]

def words : List String := paragraph22 ++ paragraph23
abbrev mustBeNorth (animal receiver : Bool) : Bool := animal || receiver
abbrev receiverFromIt (fromIt fromLakach : Bool) : Bool := fromIt && !fromLakach

theorem textualCase (a : Bool) :
    ((words.drop 19).take 6 = ["אין", "שוחט", "בצפון", "אבל", "מקבל", "בצפון"]) ∧
    (mustBeNorth false false = false ∧ mustBeNorth a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    ((words.drop 29).take 5 = ["לקח", "ולקח", "לא", "משמע", "ליה"]) ∧
    (receiverFromIt true false = true ∧ receiverFromIt w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ReceiverStandsInTheNorth
