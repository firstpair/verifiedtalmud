import VerifiedTalmud.Catalog
/-! 41a:6. The flag says whether one is an apostate. An apostate Jew. -/
namespace Talmud.ApostateCoSlaughterer
open Catalog

def words : List String := ["ת\"ש", "ב'", "אוחזין", "בסכין", "ושוחטין", "אחד", "לשום", "אחד", "מכל", "אלו", "ואחד", "לשום", "דבר", "כשר", "שחיטתו", "פסולה", "הכא", "במאי", "עסקינן", "בישראל", "מומר"]

abbrev valid3331 (apostate : Bool) : Bool := !apostate

theorem textualCase  :
    ((words.drop 1).take 4 = ["ב'", "אוחזין", "בסכין", "ושוחטין"]) ∧
    (valid3331 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["הכא", "במאי", "עסקינן", "בישראל", "מומר"]) ∧
    (valid3331 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ApostateCoSlaughterer
