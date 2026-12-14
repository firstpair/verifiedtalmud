import VerifiedTalmud.Catalog
/-! 9a:6–9. A sin known only to God is one with no awareness before or after. Count the atonement for the hidden sin and the saying about the moon as one each. -/
namespace Talmud.GoatForUnknownSin
open Catalog

def paragraph6 : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "מ\"ט", "דר'", "יהודה", "אמר", "קרא", "(במדבר", "כח,", "טו)", "ושעיר", "עזים", "אחד", "לחטאת", "לה'", "חטא", "שאין", "מכיר", "בו", "אלא", "ה'", "יהא", "שעיר", "זה", "מכפר"]
def paragraph7 : List String := ["והאי", "מיבעי", "ליה", "לכדר\"ל", "דאמר", "ר\"ל", "מה", "נשתנה", "שעיר", "של", "ר\"ח", "שנאמר", "בו", "לה'", "אמר", "הקב\"ה", "שעיר", "זה", "יהא", "כפרה", "על", "שמיעטתי", "את", "הירח"]
def paragraph8 : List String := ["א\"כ", "לימא", "קרא", "על", "ה'", "מאי", "לה'", "לכדאמרן"]
def paragraph9 : List String := ["ואימא", "כוליה", "להכי", "הוא", "דאתא", "א\"כ", "נימא", "קרא", "חטאת", "ה'", "מאי", "לה'", "שמעת", "מינה", "תרתי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev covered (knownBefore knownAfter : Bool) := !knownBefore && !knownAfter

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (b a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 5 = ["חטא", "שאין", "מכיר", "בו", "אלא"]) ∧
    (covered b a = true ↔ b = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 71).take 3 = ["שמעת", "מינה", "תרתי"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GoatForUnknownSin
