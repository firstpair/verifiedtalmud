import VerifiedTalmud.Catalog
/-! 100b:20. Use Rav Yehuda’s report from Shmuel. Compare the earlier exception involving coercion with the additional case in which the supposed betrothal was defective from the outset. In the stated example the usual refusal route is unavailable. The defect at inception gives an independent route, addressing the earlier objection about childbirth. -/
namespace Talmud.MistakenBetrothalDespiteAChild
open Catalog

def words : List String := ["ויש", "לך", "אחרת", "שאף", "על", "פי", "שלא", "נתפשה", "מותרת", "ואי", "זו", "זו", "שקדושיה", "קידושי", "טעות", "שאפילו", "בנה", "מורכב", "לה", "על", "כתפה", "ממאנת", "והולכת", "לה:"]
def context100bp19 : List String := ["משכחת", "לה", "בקידושי", "טעות", "וכדרב", "יהודה", "אמר", "שמואל", "דאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "ישמעאל", "(במדבר", "ה,", "יג)", "והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת"]
def context100bp17 : List String := ["ממאנת", "מי", "קא", "ילדה", "והתני", "רב", "ביבי", "קמיה", "דרב", "נחמן", "שלש", "נשים", "משמשות", "במוך", "קטנה", "מעוברת", "ומניקה", "קטנה", "שמא", "תתעבר", "ותמות", "מעוברת", "שמא", "תעשה", "עוברה", "סנדל", "מניקה", "שמא", "תגמול", "את", "בנה", "וימות", "ואיזו", "היא", "קטנה", "מבת", "אחת", "עשרה", "שנה", "ויום", "אחד", "עד", "בת", "שתים", "עשרה", "שנה", "ויום", "אחד", "פחות", "מיכן", "או", "יתר", "על", "כן", "משמשת", "כדרכה", "והולכת", "דברי", "רבי", "מאיר"]


def mayReturn (coerced mistaken : Bool) := coerced || mistaken
def mayLeave (mistaken ordinaryRefusal : Bool) := mistaken || ordinaryRefusal

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context100bp19.drop 9).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context100bp19.drop 6).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context100bp19.drop 13).take 3 = ["משום", "רבי", "ישמעאל"]) else
  false

theorem secondException (c m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 6 = ["שאף", "על", "פי", "שלא", "נתפשה", "מותרת"]) ∧
    (mayReturn c m ≠ c ↔ c = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem childOnHerShoulder (ordinary : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context100bp17.drop 0).take 4 = ["ממאנת", "מי", "קא", "ילדה"] ∧
     (words.drop 15).take 9 = ["שאפילו", "בנה", "מורכב", "לה", "על", "כתפה", "ממאנת", "והולכת", "לה:"]) ∧
    (mayLeave true ordinary ≠ mayLeave false ordinary ↔ ordinary = false) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> decide

end Talmud.MistakenBetrothalDespiteAChild
