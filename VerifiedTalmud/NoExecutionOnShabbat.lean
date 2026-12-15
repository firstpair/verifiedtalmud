import VerifiedTalmud.Catalog
/-! 35b:8–10. The first flag marks that Shabbat is a duty of the person, the second that such duties apply in the Land and outside it alike; with both, “throughout your habitations” adds nothing about place and must teach something else. The first flag marks that “habitations” refers to the court, by analogy with the murderer’s “statute of judgment in all your habitations”, the second that kindling (burning a condemned person) is forbidden there; with both the court does not execute on Shabbat. -/
namespace Talmud.NoExecutionOnShabbat
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "רבא", "תנא", "מושבות", "קשיא", "ליה", "מושבות", "מה", "ת\"ל", "מכדי", "שבת", "חובת", "הגוף", "היא", "וחובת", "הגוף", "נוהגת", "בין", "בארץ", "בין", "בחו\"ל", "(שמות", "לה,", "ג)", "מושבות", "דכתב", "רחמנא", "למה", "לי"]
def paragraph9 : List String := ["משום", "רבי", "ישמעאל", "אמר", "תלמיד", "אחד", "לפי", "שנאמר", "(דברים", "כא,", "כב)", "כי", "יהיה", "באיש", "חטא", "משפט", "מות", "והומת", "שומע", "אני", "בין", "בחול", "בין", "בשבת", "והא", "מה", "אני", "מקיים", "(שמות", "לא,", "יד)", "מחלליה", "מות", "יומת", "בשאר", "מלאכות", "חוץ", "ממיתת", "בית", "דין", "או", "אינו", "אלא", "אפי'", "מיתת", "ב\"ד", "ומה", "אני", "מקיים", "והומת", "בחול", "אבל", "לא", "בשבת", "או", "אינו", "אלא", "אפילו", "בשבת"]
def paragraph10 : List String := ["ת\"ל", "לא", "תבערו", "אש", "בכל", "מושבותיכם", "ולהלן", "הוא", "אומר", "(במדבר", "לה,", "כט)", "והיו", "אלה", "לכם", "לחקת", "משפט", "לדורותיכם", "בכל", "מושבותיכם", "מה", "מושבות", "האמור", "להלן", "ב\"ד", "אף", "מושבות", "האמור", "כאן", "בית", "דין", "ואמר", "רחמנא", "לא", "תבערו", "אש", "בכל", "מושבותיכם"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev habitationsNeeded (personalDuty everywhereAnyway : Bool) := personalDuty && everywhereAnyway
abbrev courtExecutesOnShabbat (habitationsMeansCourt kindlingForbidden : Bool) := !(habitationsMeansCourt && kindlingForbidden)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 30).take 3 = ["משום", "רבי", "ישמעאל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 5 = ["מכדי", "שבת", "חובת", "הגוף", "היא"]) ∧
    (habitationsNeeded true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 109).take 11 = ["מה", "מושבות", "האמור", "להלן", "ב\"ד", "אף", "מושבות", "האמור", "כאן", "בית", "דין"]) ∧
    (courtExecutesOnShabbat true k = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.NoExecutionOnShabbat
