import VerifiedTalmud.Catalog
/-! 20a:6–9. The flags mark concern that the animal discharged earlier and the possibility of a birth within the year after a discharge. Rabbi Yishmael is first said not to be concerned. Rava holds Rabbi Yishmael is concerned for a minority. The alternative has both concerned, and Rabbi Yishmael holding that a discharge rules out a birth within the year. -/
namespace Talmud.DischargeAndBirthWithinTheYear
open Catalog

def paragraph6 : List String := ["במאי", "קמיפלגי", "ר'", "ישמעאל", "ור'", "יהושע", "לימא", "בטינוף", "פוטר", "קמיפלגי", "רבי", "ישמעאל", "סבר", "טינוף", "אינו", "פוטר", "ורבי", "יהושע", "סבר", "טינוף", "פוטר"]
def paragraph7 : List String := ["אי", "דחזינן", "דטינוף", "דכולי", "עלמא", "לא", "פליגי", "דטינוף", "פוטר", "והכא", "בחוששין", "לטינוף", "קא", "מיפלגי", "רבי", "ישמעאל", "סבר", "אין", "חוששין", "לטינוף", "ור'", "יהושע", "סבר", "חוששין", "לטינוף"]
def paragraph8 : List String := ["ולא", "חייש", "והאמר", "רבא", "מחוורתא", "רבי", "ישמעאל", "כר\"מ", "ס\"ל", "דחייש", "למיעוט", "כי", "חייש", "לחומרא", "לקולא", "לא", "חייש"]
def paragraph9 : List String := ["ואיבעית", "אימא", "בין", "לקולא", "בין", "לחומרא", "חייש", "והכא", "במטנפת", "וחוזרת", "ויולדת", "בתוך", "שנתה", "קמיפלגי", "דרבי", "ישמעאל", "סבר", "מטנפת", "אינה", "חוזרת", "ויולדת", "בתוך", "שנתה", "והא", "מדאוליד", "ודאי", "לא", "טניף", "ור'", "יהושע", "סבר", "מטנפת", "חוזרת", "ויולדת", "בתוך", "שנתה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev certainFirstborn (concernedForDischarge birthAfterDischarge : Bool) := !concernedForDischarge || !birthAfterDischarge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 10).take 3 = ["רבי", "ישמעאל", "סבר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 16).take 3 = ["ורבי", "יהושע", "סבר"]) else
  if p = «rava» then decide ((words.drop 48).take 2 = ["והאמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 4 = ["בחוששין", "לטינוף", "קא", "מיפלגי"]) ∧
    (certainFirstborn c true = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 80).take 6 = ["מטנפת", "אינה", "חוזרת", "ויולדת", "בתוך", "שנתה"]) ∧
    (certainFirstborn true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DischargeAndBirthWithinTheYear
