import VerifiedTalmud.Catalog
/-! 67a:3–5. The flags separate validity after the fact from permission to act so in the first place. Rabbi Yosei made two statements and Shmuel accepts one. Rabbi Yosei is taken as Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.ValidButNotToBeDone
open Catalog

def paragraph3 : List String := ["וליחוש", "דילמא", "אמר", "להו", "לבי", "תרי", "אמרו", "לסופר", "ויכתוב", "ואתם", "חתומו", "ואזלי", "הנך", "משום", "כיסופא", "דסופר", "ומחתמי", "ליה", "לסופר", "בהדי", "חד", "מינייהו", "ובעל", "לא", "אמר", "הכי", "אמרי", "הא", "נמי", "כשר", "ולא", "תעשה", "הוא"]
def paragraph4 : List String := ["הניחא", "למ\"ד", "כשר", "ולא", "תעשה", "אלא", "למ\"ד", "כשר", "ותעשה", "מאי", "איכא", "למימר"]
def paragraph5 : List String := ["אלא", "רבי", "יוסי", "תרתי", "אמר", "ושמואל", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev practised (valid mayBeDone : Bool) := valid && mayBeDone
abbrev disagreements (statements agreed : Nat) : Nat := statements - agreed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 46).take 2 = ["רבי", "יוסי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 50).take 1 = ["ושמואל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 6 = ["הא", "נמי", "כשר", "ולא", "תעשה", "הוא"]) ∧
    (practised true m = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 48).take 10 = ["תרתי", "אמר", "ושמואל", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]) ∧
    (disagreements 2 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ValidButNotToBeDone
