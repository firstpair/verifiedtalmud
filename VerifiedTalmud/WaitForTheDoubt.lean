import VerifiedTalmud.Catalog
/-! 25b:2–3. The first flag marks their view; the second marks a person who has come into a case of doubt. Rava gives the verse behind the others’ view. Rabbi Eliezer allows the offering as a free gift. -/
namespace Talmud.WaitForTheDoubt
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "מ\"ט", "לא", "מתנית", "זימנין", "סגיאין", "תניתה", "קמי", "מר", "ומנו", "רבה", "ואמר", "לי", "הא", "מני", "רבי", "אליעזר", "היא", "דאמרו", "לו", "דתנן", "אלא", "אומרים", "לו", "המתן", "עד", "שתכנס", "לבית", "הספק"]
def paragraph3 : List String := ["אמר", "רבא", "מאי", "טעמא", "דאמרו", "לו", "אמר", "קרא", "(ויקרא", "ד,", "ב)", "אשר", "לא", "תעשינה", "בשגגה", "ואשם"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayBring (sagesView enteredDoubt : Bool) := !sagesView || enteredDoubt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 30).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 5 = ["המתן", "עד", "שתכנס", "לבית", "הספק"]) ∧
    (mayBring true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 41).take 5 = ["אשר", "לא", "תעשינה", "בשגגה", "ואשם"]) ∧
    (mayBring false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WaitForTheDoubt
