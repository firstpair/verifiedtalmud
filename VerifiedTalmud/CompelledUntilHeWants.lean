import VerifiedTalmud.Catalog
/-! 50a:3. Until he wants. Not words. -/
namespace Talmud.CompelledUntilHeWants
open Catalog

def words : List String := ["אלא", "מסיפא", "וכן", "אתה", "מוצא", "בגיטי", "נשים", "ושחרורי", "עבדים", "כופין", "אותו", "עד", "שיאמר", "רוצה", "אני", "ואמאי", "הא", "בלביה", "לא", "ניחא", "ליה", "אלא", "לאו", "משום", "דאמרינן", "דברים", "שבלב", "אינן", "דברים", "ודלמא", "שאני", "התם", "משום", "דמצוה", "לשמוע", "דברי", "חכמים"]

abbrev heartWords4994 : Bool := false

theorem textualCase  :
    ((words.drop 9).take 6 = ["כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]) ∧
    (heartWords4994 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 4 = ["דברים", "שבלב", "אינן", "דברים"]) ∧
    (heartWords4994 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompelledUntilHeWants
