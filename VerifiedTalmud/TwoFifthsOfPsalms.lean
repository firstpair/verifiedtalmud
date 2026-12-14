import VerifiedTalmud.Catalog
/-! 33a:6. Psalms is divided into five books. The complaint mentions two of them. Record the teacher first, as Rabbi Shimon son of Rabbi describes the relation to his father. -/
namespace Talmud.TwoFifthsOfPsalms
open Catalog

def words : List String := ["אמר", "מר", "יכול", "יעמוד", "מפניו", "מבית", "הכסא", "ומבית", "המרחץ", "ולא", "והא", "ר'", "חייא", "הוה", "יתיב", "בי", "מסחותא", "וחליף", "ואזיל", "רבי", "שמעון", "בר", "רבי", "ולא", "קם", "מקמיה", "ואיקפד", "ואתא", "אמר", "ליה", "לאבוה", "שני", "חומשים", "שניתי", "לו", "בספר", "תהלים", "ולא", "עמד", "מפני"]

abbrev taught (p : Person) : Option Person := if p = «rabbi-shimon-b-rabbi» then some «rabbi-chiyya» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 12).take 1 = ["חייא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 20).take 3 = ["שמעון", "בר", "רבי"]) else
  false

theorem textualCase (t b : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 31).take 6 = ["שני", "חומשים", "שניתי", "לו", "בספר", "תהלים"]) ∧
    (t = 2 → b = 5 → b - t = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 17).take 9 = ["וחליף", "ואזיל", "רבי", "שמעון", "בר", "רבי", "ולא", "קם", "מקמיה"]) ∧
    (taught «rabbi-shimon-b-rabbi» = some «rabbi-chiyya» ∧ taught «rabbi-chiyya» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoFifthsOfPsalms
