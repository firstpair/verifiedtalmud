import VerifiedTalmud.Catalog
/-! 135b:10. The first flag marks Rabbi Yoḥanan’s view, the second an examination in the recipient’s favour; for Rabbi Elazar nothing is written, since he may have meant to transfer only by a deed and there is no deed after death. “Our teacher” in whose name he sent is left unnamed. Rabbi Yoḥanan says the matter is examined: whether the deed is written follows the outcome of the examination (second flag). Ravin reports the ruling in Rabbi Abbahu’s name. -/
namespace Talmud.WriteAndGiveAHundred
open Catalog

def words : List String := ["ועוד", "תא", "שמע", "דר'", "אלעזר", "אמרה", "דשלח", "רבין", "משמיה", "דרבי", "אבהו", "הוו", "יודעים", "ששלח", "רבי", "אלעזר", "לגולה", "משום", "רבינו", "שכיב", "מרע", "שאמר", "כתבו", "ותנו", "מנה", "לפלוני", "ומת", "אין", "כותבין", "ונותנין", "שמא", "לא", "גמר", "להקנותו", "אלא", "בשטר", "ואין", "שטר", "לאחר", "מיתה", "ור'", "יוחנן", "אמר", "תיבדק"]

abbrev deedWritten (followsYohanan examinationFavours : Bool) := followsYohanan && examinationFavours

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 6).take 2 = ["דשלח", "רבין"]) else
  if p = «rabbi-abahu» then decide ((words.drop 9).take 2 = ["דרבי", "אבהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 13).take 3 = ["ששלח", "רבי", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 4 = ["ור'", "יוחנן", "אמר", "תיבדק"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 3 = ["אין", "כותבין", "ונותנין"]) ∧
    (deedWritten false x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 4 = ["ור'", "יוחנן", "אמר", "תיבדק"]) ∧
    (deedWritten true x = x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WriteAndGiveAHundred
