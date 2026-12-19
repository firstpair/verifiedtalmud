import VerifiedTalmud.Catalog
/-! 108a:7. The baraita reads security at home and the herd’s fertility as benefits enjoyed by the flood generation. Dance and music continue the sequence of benefits. The sudden descent alone marks reversal among the five selected images. -/
namespace Talmud.FloodProsperitySequence
open Catalog

def words : List String := ["ת\"ר", "דור", "המבול", "לא", "נתגאו", "אלא", "בשביל", "טובה", "שהשפיע", "להם", "הקב\"ה", "ומה", "כתיב", "בהם", "(איוב", "כא,", "ט)", "בתיהם", "שלום", "מפחד", "ולא", "שבט", "אלוה", "עליהם", "וכתיב", "(איוב", "כא,", "י)", "שורו", "עבר", "ולא", "יגעיל", "תפלט", "פרתו", "ולא", "תשכל", "וכתיב", "(איוב", "כא,", "יא)", "ישלחו", "כצאן", "עויליהם", "וילדיהם", "ירקדון", "וכתיב", "(איוב", "כא,", "יב)", "ישאו", "בתוף", "וכנור", "וישמחו", "לקול", "עוגב", "וכתיב", "יבלו", "ימיהם", "בטוב", "ושנותם", "בנעימים", "וכתיב", "וברגע", "שאול", "יחתו"]

inductive Image where
  | security | fertility | dance | music | suddenDescent
  deriving DecidableEq
def prosperity : Image → Bool
  | .suddenDescent => false
  | _ => true

theorem textualCase  :
    ((words.drop 1).take 7 = ["דור", "המבול", "לא", "נתגאו", "אלא", "בשביל", "טובה"] ∧
     (words.drop 17).take 3 = ["בתיהם", "שלום", "מפחד"] ∧
     (words.drop 32).take 4 = ["תפלט", "פרתו", "ולא", "תשכל"]) ∧
    (prosperity .security = true ∧ prosperity .fertility = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Image) :
    ((words.drop 43).take 2 = ["וילדיהם", "ירקדון"] ∧
     (words.drop 52).take 3 = ["וישמחו", "לקול", "עוגב"] ∧
     (words.drop 62).take 3 = ["וברגע", "שאול", "יחתו"]) ∧
    (prosperity x = false ↔ x = .suddenDescent) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FloodProsperitySequence
