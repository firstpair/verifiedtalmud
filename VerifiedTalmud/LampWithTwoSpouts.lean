import VerifiedTalmud.Catalog
/-! 23b:1–2. The flags record that he did leave the corner for the poor and that he left it at the end of the field, where it stays in view. Rava adds the reason of the cheats. One person for each spout. The reporter, Rav Yitzḥak bar Redifa, has no catalog entry. -/
namespace Talmud.LampWithTwoSpouts
open Catalog

def paragraph1 : List String := ["ומפני", "ביטול", "עניים", "שלא", "יהו", "עניים", "יושבין", "ומשמרין", "עכשיו", "מניח", "בעה\"ב", "פאה", "ומפני", "חשד", "שלא", "יהיו", "עוברין", "ושבין", "אומרים", "תבא", "מארה", "לאדם", "שלא", "הניח", "פאה", "בשדהו", "ומשום", "(ויקרא", "יט,", "ט)", "בל", "תכלה", "אטו", "כולהו", "לאו", "משום", "בל", "תכלה", "נינהו", "אמר", "רבא", "מפני", "הרמאין:"]
def paragraph2 : List String := ["אמר", "רב", "יצחק", "בר", "רדיפה", "א\"ר", "הונא", "נר", "שיש", "לה", "שני", "פיות", "עולה", "לב'", "בני", "אדם", "אמר", "רבא", "מילא", "קערה", "שמן", "והקיפה", "פתילות", "כפה", "עליה", "כלי", "עולה", "לכמה", "בני", "אדם", "לא", "כפה", "עליה", "כלי", "עשאה", "כמין", "מדורה", "ואפילו", "לאחד", "נמי", "אינה", "עולה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev wronglyCursed (leftPeah atEndOfField : Bool) := leftPeah && !atEndOfField

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 39).take 3 = ["אמר", "רבא", "מפני"]) else
  if p = «rav-huna» then decide ((words.drop 49).take 2 = ["הונא", "נר"]) else
  false

theorem textualCase (l e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 19).take 7 = ["תבא", "מארה", "לאדם", "שלא", "הניח", "פאה", "בשדהו"]) ∧
    (wronglyCursed l e = true ↔ l = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

theorem consequence (spouts people : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 50).take 6 = ["נר", "שיש", "לה", "שני", "פיות", "עולה"]) ∧
    (spouts = 2 → people = spouts → people = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LampWithTwoSpouts
