import VerifiedTalmud.Catalog
/-! 50a:4–5. The mishna is missing words: the evening lamb is withheld only when the new altar has not yet been inaugurated. The flags mark an inaugurated altar and a deliberate omission. Rabbi Shimon says the leniency holds only when the priests were forced or acted unwittingly; if they omitted the morning lamb deliberately, they do not offer the evening one either. -/
namespace Talmud.RabbiShimonOnTheMissedMorningLamb
open Catalog

def paragraph4 : List String := ["חסורי", "מיחסרא", "והכי", "קתני", "לא", "הקריבו", "כבש", "בבקר", "לא", "יקריבו", "בין", "הערבים", "במה", "דברים", "אמורים", "שלא", "נתחנך", "המזבח", "אבל", "נתחנך", "המזבח", "יקריבו", "בין", "הערבים"]
def paragraph5 : List String := ["אר\"ש", "אימתי", "בזמן", "שהיו", "אנוסין", "או", "שוגגין", "אבל", "אם", "היו", "מזידין", "לא", "הקריבו", "כבש", "בבקר", "לא", "יקריבו", "בין", "הערבים", "לא", "הקטירו", "קטרת", "בבקר", "יקטירו", "בין", "הערבים"]

def words : List String := paragraph4 ++ paragraph5
abbrev offerEvening (inaugurated deliberate : Bool) : Bool := inaugurated && !deliberate

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 1 = ["אר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 6 = ["במה", "דברים", "אמורים", "שלא", "נתחנך", "המזבח"]) ∧
    (offerEvening false false = false ∧ offerEvening true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 12 = ["אבל", "אם", "היו", "מזידין", "לא", "הקריבו", "כבש", "בבקר", "לא", "יקריבו", "בין", "הערבים"]) ∧
    (offerEvening i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RabbiShimonOnTheMissedMorningLamb
