import VerifiedTalmud.Catalog
/-! 71b:3. The list begins with stream and pond. Pit, fallow and another crop. -/
namespace Talmud.DividersForPeah
open Catalog

def words : List String := ["קוצר", "לשחת", "ומאכיל", "לבהמה:", "תנן", "התם", "ואלו", "מפסיקין", "לפאה", "הנחל", "והשלולית", "ודרך", "היחיד", "ודרך", "הרבים", "ושביל", "הרבים", "ושביל", "היחיד", "הקבוע", "בימות", "החמה", "ובימות", "הגשמים", "והבור", "והניר", "וזרע", "אחר"]

abbrev dividers2761 : List String := ["stream","pond","private road","public road","public path","fixed private path","pit","fallow","other crop"]

theorem textualCase  :
    ((words.drop 6).take 9 = ["ואלו", "מפסיקין", "לפאה", "הנחל", "והשלולית", "ודרך", "היחיד", "ודרך", "הרבים"]) ∧
    (dividers2761.take 2 = ["stream","pond"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 4 = ["והבור", "והניר", "וזרע", "אחר"]) ∧
    (dividers2761.length = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DividersForPeah
