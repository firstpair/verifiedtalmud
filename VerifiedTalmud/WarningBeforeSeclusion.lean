import VerifiedTalmud.Catalog
/-! 3a:4–7. There are grounds for the matter: he warned her and she secluded herself. Reish Lakish’s saying on the spirit of folly opens the passage. The first flag marks that the verse writes the warning afterwards, the second Abaye’s reading that the verb means it had already passed over him. -/
namespace Talmud.WarningBeforeSeclusion
open Catalog

def paragraph4 : List String := ["ריש", "לקיש", "אמר", "אין", "אדם", "עובר", "עבירה", "אא\"כ", "נכנס", "בו", "רוח", "שטות", "שנא'", "(במדבר", "ה,", "יב)", "איש", "איש", "כי", "תשטה", "אשתו", "תשטה", "כתיב"]
def paragraph5 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "מפני", "מה", "האמינה", "תורה", "עד", "אחד", "בסוטה", "שרגלים", "לדבר", "שהרי", "קינא", "לה", "ונסתרה", "ועד", "אחד", "מעידה", "שהיא", "טמאה"]
def paragraph6 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "והא", "כי", "כתיבה", "קינוי", "בתר", "סתירה", "וטומאה", "הוא", "דכתיבה"]
def paragraph7 : List String := ["א\"ל", "ועבר", "וכבר", "עבר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev oneWitnessBelieved (warned secluded : Bool) := warned && secluded
abbrev warningFirst (writtenAfter alreadyPast : Bool) := !writtenAfter || alreadyPast

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 5 = ["ריש", "לקיש", "אמר", "אין", "אדם"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 5 = ["דבי", "רבי", "ישמעאל", "מפני", "מה"]) else
  if p = «rav-pappa» then decide ((words.drop 47).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 49).take 4 = ["לאביי", "והא", "כי", "כתיבה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 6 = ["שרגלים", "לדבר", "שהרי", "קינא", "לה", "ונסתרה"]) ∧
    (oneWitnessBelieved true true = true ∧ oneWitnessBelieved false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 60).take 3 = ["ועבר", "וכבר", "עבר"]) ∧
    (warningFirst true true = true ∧ warningFirst true false = false ∧ warningFirst false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WarningBeforeSeclusion
