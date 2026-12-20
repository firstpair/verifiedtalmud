import VerifiedTalmud.Catalog
/-! 97b:5. Rav Huna and Rav Yehuda require payment on uncertainty alone while Rav Naḥman and Rabbi Yoḥanan exempt. For a respondent unable to swear, those positions diverge precisely if no independent oath is due. Use Rava’s partial admission in the continuation. Once an oath is independently required and cannot be taken, payment is consistent even with exemption for bare uncertainty. -/
namespace Talmud.UncertaintyWithAndWithoutAnOath
open Catalog

def words : List String := ["גמ׳", "שמעת", "מיניה", "מנה", "לי", "בידך", "והלה", "אומר", "איני", "יודע", "חייב"]
def context97bp6 : List String := ["לימא", "תהוי", "תיובתא", "דרב", "נחמן", "דאיתמר", "מנה", "לי", "בידך", "והלה", "אומר", "איני", "יודע", "רב", "הונא", "ורב", "יהודה", "אמרי", "חייב", "רב", "נחמן", "ורבי", "יוחנן", "אמרי", "פטור"]
def context97bp8 : List String := ["ה\"ד", "עסק", "שבועה", "כדרבא"]
def context97bp1 : List String := ["בשעה", "שהיתה", "שאולה", "מתה", "והלה", "אומר", "איני", "יודע", "חייב"]
def context97bp7 : List String := ["כדאמר", "רב", "נחמן", "כגון", "שיש", "עסק", "שבועה", "ביניהן", "ה\"נ", "כגון", "שיש", "עסק", "שבועה", "ביניהן"]
def context98ap1 : List String := ["דאמר", "רבא", "מנה", "לי", "בידך", "והלה", "אומר", "אין", "לך", "בידי", "אלא", "חמשים", "והשאר", "איני", "יודע", "מתוך", "שאינו", "יכול", "לישבע", "משלם"]


def pay (uncertaintyEnough oathDue cannotSwear : Bool) :=
  uncertaintyEnough || (oathDue && cannotSwear)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context97bp6.drop 13).take 2 = ["רב", "הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context97bp6.drop 15).take 2 = ["ורב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context97bp6.drop 19).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context97bp6.drop 21).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rava» then decide ((context97bp8.drop 3).take 1 = ["כדרבא"]) else
  false

theorem dispute (oath : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context97bp1.drop 4).take 5 = ["והלה", "אומר", "איני", "יודע", "חייב"] ∧
     (words.drop 3).take 7 = ["מנה", "לי", "בידך", "והלה", "אומר", "איני", "יודע"]) ∧
    (pay true oath true ≠ pay false oath true ↔ oath = false) := by
  refine ⟨by decide, ?_⟩
  cases oath <;> decide

theorem qualification (bare : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (context97bp7.drop 3).take 5 = ["כגון", "שיש", "עסק", "שבועה", "ביניהן"] ∧
     (context98ap1.drop 15).take 5 = ["מתוך", "שאינו", "יכול", "לישבע", "משלם"] ∧
     (words.drop 1).take 2 = ["שמעת", "מיניה"] ∧
     (words.drop 8).take 3 = ["איני", "יודע", "חייב"]) ∧
    (pay bare true true = true ∧ pay bare true false = pay bare false true) := by
  refine ⟨by decide, ?_⟩
  cases bare <;> decide

end Talmud.UncertaintyWithAndWithoutAnOath
