import VerifiedTalmud.Catalog
/-! 39a:3. Record whether scales are present before landing, in later growth, or at landing. Both cited paths can lack visible scales on landing. The model tracks positive scale evidence only. It does not decide species identification or other requirements. -/
namespace Talmud.ScaleGrowthAndLossAtLanding
open Catalog

def words : List String := ["תנו", "רבנן", "אין", "לו", "עכשיו", "ועתיד", "לגדל", "לאחר", "זמן", "כגון", "הסולתנית", "והעפיץ", "הרי", "זה", "מותר", "יש", "לו", "עכשיו", "ועתיד", "להשיר", "בשעה", "שעולה", "מן", "הים", "כגון", "אקונס", "ואפונס", "כטספטייס", "ואכספטייס", "ואוטנס", "מותר"]

abbrev evidenced73 (now later atLanding : Bool) := now || later || atLanding

theorem textualCase  :
    ((words.drop 2).take 7 = ["אין", "לו", "עכשיו", "ועתיד", "לגדל", "לאחר", "זמן"] ∧
     (words.drop 12).take 3 = ["הרי", "זה", "מותר"] ∧
     (words.drop 15).take 9 = ["יש", "לו", "עכשיו", "ועתיד", "להשיר", "בשעה", "שעולה", "מן", "הים"]) ∧
    (evidenced73 false true false = true ∧ evidenced73 true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n l : Bool) :
    ((words.drop 5).take 4 = ["ועתיד", "לגדל", "לאחר", "זמן"] ∧
     (words.drop 18).take 6 = ["ועתיד", "להשיר", "בשעה", "שעולה", "מן", "הים"]) ∧
    (evidenced73 n l false = false ↔ n = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases l <;> decide

end Talmud.ScaleGrowthAndLossAtLanding
