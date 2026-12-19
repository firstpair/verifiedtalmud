import VerifiedTalmud.Catalog
/-! 9a:5. As they are. Exists. -/
namespace Talmud.TefillinWrittenAsWritten
open Catalog

def words : List String := ["תפלין", "ומזוזות", "מ\"ט", "משום", "דכתיב", "בהו", "(דברים", "ו,", "ו)", "והיו", "בהוייתן", "יהו", "מאי", "תרגום", "שכתבו", "מקרא", "איכא", "בשלמא", "תורה", "איכא", "(בראשית", "לא,", "מז)", "יגר", "שהדותא", "אלא", "הכא", "מאי", "תרגום", "איכא"]

abbrev asWritten4901 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 3 = ["והיו", "בהוייתן", "יהו"]) ∧
    (asWritten4901 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 2 = ["יגר", "שהדותא"]) ∧
    (asWritten4901 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TefillinWrittenAsWritten
