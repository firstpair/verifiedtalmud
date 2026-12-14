import VerifiedTalmud.Catalog
/-! 37b:11–15. The first flag marks an intention formed before death, the second one formed after. Whatever purifies for Beit Shammai also purifies for Beit Hillel. The later intention purifies the other doorways from now on but not retroactively, which shows that he rejects retroactive designation; the Gemara therefore reverses the views of Rabbi Hoshaya and Rabbi Yoḥanan. -/
namespace Talmud.DoorwaysAfterTheDeathAndRetroactiveChoice
open Catalog

def paragraph11 : List String := ["מאי", "הוי", "עלה", "ר'", "הושעיא", "אמר", "יש", "ברירה", "ור'", "יוחנן", "אמר", "אין", "ברירה"]
def paragraph12 : List String := ["וסבר", "ר'", "הושעיא", "יש", "ברירה", "והתנן", "המת", "בבית", "ולו", "פתחים", "הרבה", "כולן", "טמאים", "נפתח", "אחד", "מהן", "הוא", "טמא", "וכולן", "טהורים", "חשב", "להוציאו", "באחד", "מהן", "או", "בחלון", "שיש", "בו", "ארבעה", "על", "ארבעה", "מצלת", "על", "הפתחים", "כולן"]
def paragraph13 : List String := ["ב\"ש", "אומרים", "והוא", "שחשב", "עליו", "עד", "שלא", "ימות", "המת", "וב\"ה", "אומרים", "אף", "משימות", "המת"]
def paragraph14 : List String := ["ואתמר", "עלה", "אמר", "ר'", "הושעיא", "לטהר", "את", "הפתחים", "מכאן", "ולהבא", "מכאן", "ולהבא", "אין", "למפרע", "לא"]
def paragraph15 : List String := ["אפוך", "ר'", "הושעיא", "אמר", "אין", "ברירה", "ור'", "יוחנן", "אמר", "יש", "ברירה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev pureByShammai (before after : Bool) := before
abbrev pureByHillel (before after : Bool) := before || after
abbrev purifiesBack (retroactive decidedLater : Bool) := decidedLater && !retroactive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 4).take 1 = ["הושעיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b a : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 59).take 3 = ["אף", "משימות", "המת"]) ∧
    (pureByShammai b a = true → pureByHillel b a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 72).take 5 = ["מכאן", "ולהבא", "אין", "למפרע", "לא"]) ∧
    (purifiesBack false true = true ∧ purifiesBack true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoorwaysAfterTheDeathAndRetroactiveChoice
