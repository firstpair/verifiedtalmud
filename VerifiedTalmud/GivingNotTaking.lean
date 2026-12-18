import VerifiedTalmud.Catalog
/-! 25a:4. The flag says whether the miracle took something back. Heaven gives but does not take back. -/
namespace Talmud.GivingNotTaking
open Catalog

def words : List String := ["(אמרה", "ליה)", "ניחא", "לך", "דמיכל", "אכלי", "כולי", "עלמא", "אפתורא", "דמשלם", "ואנן", "אפתורא", "דמחסר", "אמרה", "ליה", "ומאי", "נעביד", "בעי", "רחמי", "דנשקלינהו", "מינך", "בעי", "רחמי", "ושקלוהו", "תנא", "גדול", "היה", "נס", "אחרון", "יותר", "מן", "הראשון", "דגמירי", "דמיהב", "יהבי", "מישקל", "לא", "שקלי"]

abbrev greater2290 (takenBack : Bool) := takenBack

theorem textualCase  :
    ((words.drop 25).take 7 = ["גדול", "היה", "נס", "אחרון", "יותר", "מן", "הראשון"]) ∧
    (greater2290 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 6 = ["דגמירי", "דמיהב", "יהבי", "מישקל", "לא", "שקלי"]) ∧
    (greater2290 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GivingNotTaking
