import VerifiedTalmud.Catalog
/-! 6b:11. Use the judicial context in Numbers for the student’s derivation in Rabbi Yishmael’s name. Compare inclusion of the court with the proposed exception for judicial fire. Hold inclusion of court fire fixed. Classifying kindling alone as a simple prohibition with Rabbi Yosei, or as a separate labor with Rabbi Natan, changes the proposed severe example while preserving the restriction. -/
namespace Talmud.HabitationsAndTheCourt
open Catalog

def words : List String := ["מה", "מושבות", "האמורים", "להלן", "בב\"ד", "אף", "מושבות", "האמורים", "כאן", "בב\"ד", "ואמר", "רחמנא", "לא", "תבערו"]
def context6bp9 : List String := ["משום", "רבי", "ישמעאל", "אמר", "תלמיד", "אחד", "לפי", "שנאמר", "(דברים", "כא,", "כב)", "וכי", "יהיה", "באיש", "חטא", "משפט", "מות", "והומת", "שומע", "אני", "בין", "בחול", "בין", "בשבת", "ומה", "אני", "מקיים", "(שמות", "לא,", "יד)", "מחלליה", "מות", "יומת", "בשאר", "מלאכות", "חוץ", "ממיתת", "ב\"ד", "או", "אינו", "אלא", "אפילו", "מיתת", "ב\"ד", "ומה", "אני", "מקיים", "והומת", "בחול", "ולא", "בשבת"]
def context6bp10 : List String := ["או", "אינו", "אלא", "אפילו", "בשבת", "ת\"ל", "לא", "תבערו", "אש", "בכל", "מושבותיכם", "ולהלן", "הוא", "אומר", "(במדבר", "לה,", "כט)", "והיו", "אלה", "לכם", "לחוקת", "משפט", "לדורותיכם", "בכל", "מושבותיכם"]
def context6bp12 : List String := ["מאי", "לאו", "רבי", "נתן", "היא", "דאמר", "לחלק", "יצתה", "וטעמא", "דכתב", "רחמנא", "לא", "תבערו", "הא", "לאו", "הכי", "דחי"]
def context6bp13 : List String := ["לא", "רבי", "יוסי", "ותיהוי", "נמי", "ר'", "יוסי", "אימר", "דאמר", "רבי", "יוסי", "הבערה", "ללאו", "יצתה", "הבערה", "גרידתא"]


def barred (sabbath court tied : Bool) := sabbath && (!court || tied)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context6bp9.drop 0).take 3 = ["משום", "רבי", "ישמעאל"]) else
  if p = «rabbi-natan-habavli» then decide ((context6bp12.drop 2).take 2 = ["רבי", "נתן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context6bp13.drop 1).take 2 = ["רבי", "יוסי"]) else
  false

theorem whereTheAnalogyMatters (s c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context6bp10.drop 20).take 5 = ["לחוקת", "משפט", "לדורותיכם", "בכל", "מושבותיכם"] ∧
     (words.drop 0).take 10 = ["מה", "מושבות", "האמורים", "להלן", "בב\"ד", "אף", "מושבות", "האמורים", "כאן", "בב\"ד"]) ∧
    (barred s c true ≠ barred s c false ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem scopeBeforeSeverity (severe : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 4 = ["ואמר", "רחמנא", "לא", "תבערו"]) ∧
    (barred true true true = true ∧ (barred true true true && severe) = severe) := by
  refine ⟨by decide, ?_⟩
  cases severe <;> decide

end Talmud.HabitationsAndTheCourt
