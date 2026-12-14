import VerifiedTalmud.Catalog
/-! 27b:8–9. Man was created on the sixth day. Counting that day as the first, the day after Shabbat is the third. This is Rabbi Shmuel bar Naḥmani’s reason; Rabbi Yoḥanan gives a different one. The first flag marks that Shabbat has begun, the second that it has ended. The soul is given on Shabbat eve and taken when Shabbat goes out. -/
namespace Talmud.SundayFastReasons
open Catalog

def paragraph8 : List String := ["באחד", "בשבת", "מ\"ט", "לא", "אמר", "ר'", "יוחנן", "מפני", "הנוצרים", "ר'", "שמואל", "בר", "נחמני", "אמר", "מפני", "שהוא", "שלישי", "ליצירה"]
def paragraph9 : List String := ["ריש", "לקיש", "אמר", "מפני", "נשמה", "יתירה", "דאמר", "ריש", "לקיש", "נשמה", "יתירה", "ניתנה", "בו", "באדם", "בע\"ש", "במוצאי", "שבת", "נוטלין", "אותה", "ממנו", "שנאמר", "(שמות", "לא,", "יז)", "שבת", "וינפש", "כיון", "ששבת", "וי", "אבדה", "נפש:"]

def words : List String := paragraph8 ++ paragraph9
abbrev hasAddedSoul (shabbat ended : Bool) := shabbat && !ended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["יוחנן", "מפני", "הנוצרים"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 10).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 3 = ["ריש", "לקיש", "אמר"]) else
  false

theorem textualCase (f s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 4 = ["מפני", "שהוא", "שלישי", "ליצירה"]) ∧
    (f = 6 → s = f + 2 → s - f + 1 = 3 ∧ s - 7 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 27).take 5 = ["נשמה", "יתירה", "ניתנה", "בו", "באדם"]) ∧
    (hasAddedSoul s e = true ↔ (s = true ∧ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.SundayFastReasons
