import VerifiedTalmud.Catalog
/-! 81a:1. The introduction on 80b identifies Shmuel addressing Rav Yehuda. Merely replacing a direct accusation with an unmistakable rebuke leaves the concern about embarrassment intact. The son cites the verse without making the connection to his father’s action obvious. The two flags describe the manner of correction. -/
namespace Talmud.CorrectingAFatherByCitingTheVerse
open Catalog

def words : List String := ["לא", "תימא", "ליה", "לאבוך", "הכי", "דתניא", "הרי", "שהיה", "אביו", "עובר", "על", "דברי", "תורה", "לא", "יאמר", "לו", "אבא", "עברת", "על", "דברי", "תורה", "אלא", "אומר", "לו", "אבא", "כך", "כתיב", "בתורה", "סוף", "סוף", "היינו", "הך", "אלא", "אומר", "לו", "אבא", "מקרא", "כתוב", "בתורה", "כך", "(הוא):"]

abbrev circumspect820 (direct obvious : Bool) := !direct && !obvious

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 5 = ["לא", "תימא", "ליה", "לאבוך", "הכי"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 8 = ["לא", "יאמר", "לו", "אבא", "עברת", "על", "דברי", "תורה"] ∧
     (words.drop 21).take 11 = ["אלא", "אומר", "לו", "אבא", "כך", "כתיב", "בתורה", "סוף", "סוף", "היינו", "הך"]) ∧
    (circumspect820 true true = circumspect820 false true ∧ circumspect820 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 9 = ["אלא", "אומר", "לו", "אבא", "מקרא", "כתוב", "בתורה", "כך", "(הוא):"]) ∧
    (circumspect820 d o = true ↔ d = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

end Talmud.CorrectingAFatherByCitingTheVerse
