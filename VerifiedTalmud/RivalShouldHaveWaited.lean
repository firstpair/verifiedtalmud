import VerifiedTalmud.Catalog
/-! 91b:5. The flags record that the rival remarried and that the sister-in-law proved to be an aylonit. The answer given is that she should have waited. Without remarriage the model imposes nothing. -/
namespace Talmud.RivalShouldHaveWaited
open Catalog

def words : List String := ["אמר", "רב", "שימי", "בר", "אשי", "תא", "שמע", "הכונס", "את", "יבמתו", "והלכה", "צרתה", "ונשאת", "ונמצאת", "זו", "אילונית", "תצא", "מזה", "ומזה", "וכל", "הדרכים", "האלו", "בה", "ואמאי", "נימא", "מאי", "הוה", "לה", "למיעבד", "איבעי", "לה", "לאמתוני"]

abbrev mustLeave (remarried aylonit : Bool) := remarried && aylonit

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 2).take 3 = ["שימי", "בר", "אשי"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 10).take 6 = ["והלכה", "צרתה", "ונשאת", "ונמצאת", "זו", "אילונית"]) ∧
    (mustLeave m f = true ↔ m = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 29).take 3 = ["איבעי", "לה", "לאמתוני"]) ∧
    (mustLeave false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RivalShouldHaveWaited
