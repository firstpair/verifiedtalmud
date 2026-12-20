import VerifiedTalmud.Catalog
import VerifiedTalmud.LotOrSpokenDesignation
/-! 41a:6–7, 41a:10–11, 41a:12. Use Rav Ḥisda’s two times as explained by Rav Shimi bar Ashi. Rava can admit the goat’s lot outside those times while limiting the suggested analogy for speech to the two times. Compare an already designated sin offering fund (1) with a burnt offering fund (0). Count the sum available for the new obligation through this specific route only. Rav Sheshet invokes Rabbi Elazar in Rabbi Oshaya’s name on the inadequate offering. In the repair, designation is traced to the original setting aside. A later repetition adds no new effective time. -/
namespace Talmud.DesignationAndItsTiming
open Catalog

def paragraph6 : List String := ["ת\"ל", "ועשהו", "חטאת", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]
def paragraph7 : List String := ["והא", "הכא", "דלאו", "שעת", "לקיחה", "ולאו", "שעת", "עשייה", "היא", "וקתני", "דקבע"]
def paragraph10 : List String := ["ת\"ש", "מטמא", "מקדש", "עני", "והפריש", "מעות", "לקינו", "והעשיר", "ואח\"כ", "אמר", "אלו", "לחטאתו", "ואלו", "לעולתו"]
def paragraph11 : List String := ["מוסיף", "ומביא", "חובתו", "מדמי", "חטאתו", "ואין", "מוסיף", "ומביא", "חובתו", "מדמי", "עולתו"]
def paragraph12 : List String := ["והא", "הכא", "דלאו", "שעת", "לקיחה", "ולאו", "שעת", "עשייה", "היא", "וקתני", "דקבע"]
def context41ap2 : List String := ["אמר", "רב", "חסדא", "אין", "הקינין", "מתפרשות", "אלא", "או", "בלקיחת", "בעלים", "או", "בעשיית", "כהן"]
def context41ap3 : List String := ["אמר", "רב", "שימי", "בר", "אשי", "מ\"ט", "דרב", "חסדא", "דכתיב", "(ויקרא", "יב,", "ח)", "ולקחה", "(ויקרא", "טו,", "טו)", "ועשה", "או", "בלקיחה", "או", "בעשייה"]
def context41ap8 : List String := ["אמר", "רבא", "הכי", "קאמר", "מה", "במקום", "שלא", "קידש", "הגורל", "ואפילו", "בשעת", "לקיחה", "ואפילו", "בשעת", "עשייה", "קידש", "השם", "בשעת", "לקיחה", "ובשעת", "עשייה", "מקום", "שקידש", "הגורל", "שלא", "בשעת", "לקיחה", "ושלא", "בשעת", "עשייה", "אינו", "דין", "שיקדש", "השם", "בשעת", "לקיחה", "ובשעת", "עשייה"]
def context41ap13 : List String := ["אמר", "רב", "ששת", "ותסברא", "והאמר", "ר'", "אלעזר", "אמר", "ר'", "הושעיא", "מטמא", "מקדש", "עשיר", "והביא", "קרבן", "עני", "לא", "יצא", "וכיון", "דלא", "יצא", "היכי", "קבע"]
def context41ap14 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "שכבר", "אמר", "מעניותו", "ה\"נ", "שכבר", "אמר", "משע'", "הפרשה"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12

def timely (taking service : Bool) := taking || service
def topUp (sinMoney amount extra : Nat) := if sinMoney = 1 then amount + extra else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context41ap2.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rav-shimi-b-ashi» then decide ((context41ap3.drop 1).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  if p = «rava» then decide ((context41ap8.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-sheshet» then decide ((context41ap13.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context41ap13.drop 6).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((context41ap13.drop 9).take 1 = ["הושעיא"]) else
  false

theorem distinctClocks (l s p a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["הגורל", "עושה", "חטאת"] ∧
     (words.drop 12).take 6 = ["דלאו", "שעת", "לקיחה", "ולאו", "שעת", "עשייה"]) ∧
    ((LotOrSpokenDesignation.goat l s = true ∧ timely p a = false) ↔ l = true ∧ p = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> cases p <;> cases a <;> decide

theorem moneyForTheLargerOffering (a b : Nat) :
    ((words.drop 25).take 4 = ["והפריש", "מעות", "לקינו", "והעשיר"] ∧
     (words.drop 35).take 5 = ["מוסיף", "ומביא", "חובתו", "מדמי", "חטאתו"]) ∧
    (topUp 0 a b < topUp 1 a b ↔ 0 < a ∨ 0 < b) := by
  refine ⟨by decide, ?_⟩
  simp [topUp] <;> omega

theorem earlierStatement (early late : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (context41ap14.drop 5).take 3 = ["שכבר", "אמר", "מעניותו"] ∧
     (words.drop 46).take 11 = ["והא", "הכא", "דלאו", "שעת", "לקיחה", "ולאו", "שעת", "עשייה", "היא", "וקתני", "דקבע"]) ∧
    ((timely early false || (late && timely false false)) = early) := by
  refine ⟨by decide, ?_⟩
  cases early <;> cases late <;> decide

end Talmud.DesignationAndItsTiming
