import VerifiedTalmud.Catalog
/-! 57b:4. Each repeated statement that the blood did not settle contributes a false entry. The doubled name alone does not establish the catalog identity of Zechariah son of Berechiah. The closing address is the fourth entry in this transcription. Only then does the narrator say the blood settled. -/
namespace Talmud.ZechariahsNameAndTheFinalAppeal
open Catalog

def words : List String := ["אמר", "להו", "אנא", "מפייסנא", "ליה", "אייתי", "סנהדרי", "גדולה", "וסנהדרי", "קטנה", "קטל", "עילויה", "ולא", "נח", "בחורים", "ובתולות", "קטל", "עילויה", "ולא", "נח", "אייתי", "תינוקות", "של", "בית", "רבן", "קטל", "עילויה", "ולא", "נח", "א\"ל", "זכריה", "זכריה", "טובים", "שבהן", "איבדתים", "ניחא", "לך", "דאבדינהו", "לכולהו", "כדאמר", "ליה", "הכי", "נח"]

abbrev settled := [false,false,false,true]

theorem textualCase  :
    ((words.drop 12).take 2 = ["ולא", "נח"] ∧
     (words.drop 30).take 2 = ["זכריה", "זכריה"]) ∧
    (settled.take 3 = [false,false,false] ∧ true ∉ settled.take 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 4 = ["כדאמר", "ליה", "הכי", "נח"]) ∧
    (settled.drop 3 = [true] ∧ settled.count true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZechariahsNameAndTheFinalAppeal
