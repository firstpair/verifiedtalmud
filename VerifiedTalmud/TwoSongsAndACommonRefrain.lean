import VerifiedTalmud.Catalog
/-! 53a:2. Youth and old age exchange positions. The first group praises an unembarrassed old age and the second praises atonement for youth. The closing refrain praises innocence and also offers repentance and forgiveness to one who sinned. -/
namespace Talmud.TwoSongsAndACommonRefrain
open Catalog

def words : List String := ["חסידים", "ואנשי", "מעשה", "כו':", "ת\"ר", "יש", "מהן", "אומרים", "אשרי", "ילדותנו", "שלא", "ביישה", "את", "זקנותנו", "אלו", "חסידים", "ואנשי", "מעשה", "ויש", "מהן", "אומרים", "אשרי", "זקנותנו", "שכפרה", "את", "ילדותנו", "אלו", "בעלי", "תשובה", "אלו", "ואלו", "אומרים", "אשרי", "מי", "שלא", "חטא", "ומי", "שחטא", "ישוב", "וימחול", "לו"]

abbrev youth292 := (words.drop 8).take 6
abbrev age292 := (words.drop 21).take 5
abbrev refrain292 := words.drop 29

theorem textualCase  :
    ((words.drop 8).take 6 = ["אשרי", "ילדותנו", "שלא", "ביישה", "את", "זקנותנו"] ∧
     (words.drop 21).take 5 = ["אשרי", "זקנותנו", "שכפרה", "את", "ילדותנו"]) ∧
    (youth292[1]? = age292.getLast? ∧ age292[1]? = youth292.getLast? ∧ youth292[1]? ≠ age292[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 12 = ["אלו", "ואלו", "אומרים", "אשרי", "מי", "שלא", "חטא", "ומי", "שחטא", "ישוב", "וימחול", "לו"]) ∧
    (refrain292.take 3 = ["אלו","ואלו","אומרים"] ∧ refrain292.drop 7 = ["ומי","שחטא","ישוב","וימחול","לו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSongsAndACommonRefrain
