import VerifiedTalmud.Catalog
/-! 36a:3–5. The first flag says the child has been born, the second that it is viable. Only a viable child, once born, exempts the rival; until then she may not marry. The first flag says the yevama is pregnant, the second that the ruling follows Reish Lakish. He holds that neither ḥalitza nor intercourse with a pregnant woman counts, so the rival may not marry lest the child not survive. -/
namespace Talmud.PregnantYevamaRivalMayNotMarry
open Catalog

def paragraph3 : List String := ["תניא", "כוותיה", "דרבא", "הכונס", "יבמתו", "ונמצאת", "מעוברת", "הרי", "זו", "לא", "תנשא", "צרתה", "שמא", "יהא", "ולד", "בן", "קיימא", "ואין", "ביאה", "וחליצה", "פוטרת", "אלא", "ולד", "פוטר", "והולד", "אין", "פוטרה", "עד", "שיצא", "לאויר", "העולם"]
def paragraph4 : List String := ["טעמא", "דשמא", "יהא", "ולד", "בן", "קיימא", "הוא", "הא", "לא", "הוי", "ולד", "בן", "קיימא", "מיפטר", "צרתה", "לימא", "תיהוי", "תיובתא", "דר\"ל"]
def paragraph5 : List String := ["אמר", "לך", "ר\"ל", "הכי", "קתני", "הכונס", "יבמתו", "ונמצאת", "מעוברת", "הרי", "זו", "לא", "תנשא", "צרתה", "שמא", "לא", "יהא", "הולד", "בן", "קיימא", "וחליצת", "מעוברת", "לא", "שמה", "חליצה", "וביאת", "מעוברת", "לא", "שמה", "ביאה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev childExempts (born viable : Bool) : Bool := born && viable
abbrev pregnantActCounts (pregnant lakishView : Bool) : Bool := !(pregnant && lakishView)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["כוותיה", "דרבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 50).take 3 = ["אמר", "לך", "ר\"ל"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 9 = ["ולד", "פוטר", "והולד", "אין", "פוטרה", "עד", "שיצא", "לאויר", "העולם"]) ∧
    (childExempts false v = false ∧ childExempts true true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 70).take 5 = ["וחליצת", "מעוברת", "לא", "שמה", "חליצה"]) ∧
    (pregnantActCounts true true = false ∧ pregnantActCounts false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PregnantYevamaRivalMayNotMarry
