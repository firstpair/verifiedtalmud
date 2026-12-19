import VerifiedTalmud.Catalog
/-! 2a:5. Rav Aḥa son of Rava presses Rav Ashi on the word everyone. A rule giving effect to vows by everyone can coexist with a choice to refrain. Test when capacity produces an actual undertaking. At 2a:6 Rabbi Meir prefers abstention. The favorable case under Rabbi Yehuda is limited here to designating a particular object and fulfilling the vow. Capacity is unchanged. -/
namespace Talmud.EveryoneAndTheChoiceToVow
open Catalog

def words : List String := ["אלא", "הכל", "מעריכין", "ונערכין", "נודרין", "ונידרין", "הכי", "נמי", "דלכתחלה", "והא", "כתיב", "(דברים", "כג,", "כג)", "וכי", "תחדל", "לנדור", "לא", "יהיה", "בך", "חטא"]

def context2ap3 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "וכל", "הכל", "לכתחלה", "הוא", "אלא", "מעתה", "הכל", "ממירין", "אחד", "האנשים", "ואחד", "הנשים", "ה\"נ", "דלכתחלה", "הוא", "והא", "כתיב", "(ויקרא", "כז,", "י)", "לא", "יחליפנו", "ולא", "ימיר", "אותו", "טוב", "ברע", "או", "רע", "בטוב"]
def context2ap6 : List String := ["וכתיב", "(קהלת", "ה,", "ד)", "טוב", "אשר", "לא", "תדור", "משתדור", "ולא", "תשלם", "ותניא", "טוב", "מזה", "ומזה", "שאינו", "נודר", "כל", "עיקר", "דברי", "רבי", "מאיר", "ר'", "יהודה", "אומר", "טוב", "מזה", "ומזה", "נודר", "ומשלם", "ואפי'", "רבי", "יהודה", "לא", "קאמר", "אלא", "באומר", "הרי", "זו", "אבל"]
def undertaking (capable vows : Bool) := capable && vows
def favors (judah specified fulfilled : Bool) := judah && specified && fulfilled
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((context2ap3.drop 2).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((context2ap3.drop 6).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-meir» then decide ((context2ap6.drop 20).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context2ap6.drop 22).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (vowed : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 1).take 5 = ["הכל", "מעריכין", "ונערכין", "נודרין", "ונידרין"] ∧
     (words.drop 6).take 3 = ["הכי", "נמי", "דלכתחלה"] ∧
     (words.drop 14).take 7 = ["וכי", "תחדל", "לנדור", "לא", "יהיה", "בך", "חטא"]) ∧
    (undertaking true vowed ≠ undertaking false vowed ↔ vowed = true) := by
  refine ⟨by decide, ?_⟩
  cases vowed <;> decide

theorem consequence (specified paid : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 7 = ["וכי", "תחדל", "לנדור", "לא", "יהיה", "בך", "חטא"]) ∧
    (((context2ap6.drop 15).take 4 = ["שאינו", "נודר", "כל", "עיקר"] ∧ (context2ap6.drop 35).take 4 = ["אלא", "באומר", "הרי", "זו"]) ∧ (favors true specified paid ≠ favors false specified paid ↔ specified = true ∧ paid = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases specified <;> cases paid <;> decide

end Talmud.EveryoneAndTheChoiceToVow
