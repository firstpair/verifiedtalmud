import VerifiedTalmud.Catalog
/-! 34a:4–6. The flags mark which reading he follows here and in the cited baraita; the objection is that they differ. Rabbi Yehoshua requires guarding only what is fit now; Rabbi Eliezer also what Elijah may yet declare pure. -/
namespace Talmud.GuardingSuspendedTeruma
open Catalog

def paragraph4 : List String := ["למימרא", "דר'", "אליעזר", "סבר", "יש", "אם", "למקרא", "ורמינהי", "(שמות", "כא,", "ח)", "בבגדו", "בה", "כיון", "שפירש", "טליתו", "עליה", "שוב", "אינו", "רשאי", "למוכרה", "דברי", "ר\"ע"]
def paragraph5 : List String := ["ר\"א", "אומר", "כיון", "שבגד", "בה", "שוב", "אינו", "רשאי", "למוכרה"]
def paragraph6 : List String := ["אלא", "הכא", "בהא", "קמיפלגי", "ר'", "יהושע", "סבר", "הראויה", "לך", "שמור", "ושאינה", "ראויה", "לך", "לא", "תשמור", "ור\"א", "הא", "נמי", "ראויה", "היא", "שמא", "יבוא", "אליהו", "ויטהרנה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev consistent (hereVocalized thereVocalized : Bool) := hereVocalized == thereVocalized
abbrev guard (followsYehoshua fitNow : Bool) := fitNow || !followsYehoshua

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 3 = ["דר'", "אליעזר", "סבר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 37).take 3 = ["יהושע", "סבר", "הראויה"]) else
  if p = «elijah» then decide ((words.drop 53).take 2 = ["יבוא", "אליהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 4).take 3 = ["יש", "אם", "למקרא"]) ∧
    (consistent true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 52).take 4 = ["שמא", "יבוא", "אליהו", "ויטהרנה"]) ∧
    (guard y false = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.GuardingSuspendedTeruma
