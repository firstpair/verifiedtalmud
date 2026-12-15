import VerifiedTalmud.Catalog
/-! 87a:5. Place 2 is the Temple, 1 Eretz Yisrael, 0 the other lands. “And ascend” shows the Temple is higher than the land. Jeremiah’s “who brought up … from the land of the north and from all the lands” shows it. -/
namespace Talmud.TempleHigherThanTheLand
open Catalog

def words : List String := ["בשלמא", "בית", "המקדש", "גבוה", "מא\"י", "דכתיב", "ועלית", "אלא", "א\"י", "גבוה", "מכל", "הארצות", "מנא", "ליה", "דכתיב", "(ירמיהו", "כג,", "ז)", "לכן", "הנה", "ימים", "באים", "נאם", "ה'", "(לא", "יאמר)", "חי", "ה'", "אשר", "העלה", "את", "בני", "ישראל", "מארץ", "מצרים", "כי", "אם", "חי", "ה'", "אשר", "העלה", "ואשר", "הביא", "את", "זרע", "בית", "ישראל", "מארץ", "צפונה", "ומכל", "הארצות", "אשר", "הדחתים", "שם", "וישבו", "על", "אדמתם"]

abbrev elevation (place : Nat) : Nat := if place == 2 then 2 else if place == 1 then 1 else 0

theorem textualCase  :
    ((words.drop 1).take 3 = ["בית", "המקדש", "גבוה"]) ∧
    (elevation 2 > elevation 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["גבוה", "מכל", "הארצות"]) ∧
    (elevation 1 > elevation 0 ∧ elevation 2 > elevation 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleHigherThanTheLand
