import VerifiedTalmud.Catalog
/-! 107b:7–8. Count learning and teaching separately and the two related marital clauses together. This is a reading of the baraita’s enumeration and makes no assertion of medical efficacy. Treat removal of jealousy and introduction of love as one paired change. Some say this in addition to the numbered list. -/
namespace Talmud.CountingThePraisesOfMorningBread
open Catalog

def paragraph7 : List String := ["ת\"ר", "י\"ג", "דברים", "נאמרו", "בפת", "שחרית", "מצלת", "מן", "החמה", "ומן", "הצנה", "ומן", "הזיקין", "ומן", "המזיקין", "ומחכימת", "פתי", "וזוכה", "בדין", "ללמוד", "תורה", "וללמד", "ודבריו", "נשמעין", "ותלמודו", "מתקיים", "בידו"]
def paragraph8 : List String := ["ואין", "בשרו", "מעלה", "הבל", "ונזקק", "לאשתו", "ואינו", "מתאוה", "לאשה", "אחרת", "והורגת", "כינה", "שבבני", "מעים", "וי\"א", "אף", "מוציא", "את", "הקנאה", "ומכניס", "את", "האהבה"]

def words : List String := paragraph7 ++ paragraph8
abbrev first1508 := ["heat","cold","wind","spirits","wisdom","judgment","learning","teaching","being heard","retaining study"]
abbrev rest1508 := ["perspiration","marital fidelity","intestinal louse"]
abbrev count1508 (extra : Bool) := first1508.length + rest1508.length + extra.toNat

theorem textualCase  :
    ((words.drop 1).take 5 = ["י\"ג", "דברים", "נאמרו", "בפת", "שחרית"] ∧
     (words.drop 19).take 8 = ["ללמוד", "תורה", "וללמד", "ודבריו", "נשמעין", "ותלמודו", "מתקיים", "בידו"] ∧
     (words.drop 31).take 10 = ["ונזקק", "לאשתו", "ואינו", "מתאוה", "לאשה", "אחרת", "והורגת", "כינה", "שבבני", "מעים"]) ∧
    ((first1508 ++ rest1508).Nodup ∧ count1508 false = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 41).take 8 = ["וי\"א", "אף", "מוציא", "את", "הקנאה", "ומכניס", "את", "האהבה"]) ∧
    ((count1508 e = 13 ↔ e = false) ∧ (count1508 e = 14 ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.CountingThePraisesOfMorningBread
