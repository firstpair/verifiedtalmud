import VerifiedTalmud.Catalog
/-! 10a:8, 10a:9, 10a:10. Interpret Ulla’s question as looking for an independent basis for lashes in cases without the corresponding retaliatory remedy. The flags model applicability of these sources, not cumulative penalties. In Ulla’s reading the later witnesses reverse the original condemnation and expose the first pair. Compare this sequence with merely obtaining a favorable result, which does not by itself supply a reversal. Model ordinary eligibility for lashes here as requiring both a prohibition and an act. Test a separate basis for the speech-only case while keeping that prohibition fixed. -/
namespace Talmud.IdentifyingTheTargetOfExoneration
open Catalog

def paragraph8 : List String := ["רמז", "לעדים", "זוממין", "והא", "כתיב", "(דברים", "יט,", "יט)", "כאשר", "זמם", "אלא", "רמז", "לעדים", "זוממין", "שלוקין", "מניין", "דכתיב", "(דברים", "כה,", "א)", "והצדיקו", "את", "הצדיק", "והרשיעו", "את", "הרשע"]
def paragraph9 : List String := ["משום", "דהצדיקו", "את", "הצדיק", "והרשיעו", "את", "הרשע", "והיה", "אם", "בן", "הכות", "הרשע", "אלא", "עדים", "שהרשיעו", "את", "הצדיק", "ואתו", "עדי", "אחריני", "והצדיקו", "את", "הצדיק", "דמעיקרא", "ושוינהו", "להנך", "רשעים", "והיה", "אם", "בן", "הכות", "הרשע"]
def paragraph10 : List String := ["ותיפוק", "ליה", "(שמות", "כ,", "יב)", "מלא", "תענה", "משום", "דהוה", "ליה", "לאו", "שאין", "בו", "מעשה", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו:"]
def context10ap7 : List String := ["אלא", "מעתה", "(דברים", "כה,", "א)", "והצדיקו", "שנים", "והרשיעו", "שנים", "הרי", "כאן", "שבעה", "ההוא", "מיבעי", "ליה", "כדעולא", "דאמר", "עולא", "רמז", "לעדים", "זוממין", "מן", "התורה", "מניין"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10

def witnessRule (plot reciprocal specialText : Bool) :=
  plot && (reciprocal || specialText)
def reassigned (previouslyCondemned laterCleared : Bool) :=
  previouslyCondemned && laterCleared

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context10ap7.drop 16).take 2 = ["דאמר", "עולא"]) else
  false

theorem whichQuestion (p r : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 3).take 7 = ["והא", "כתיב", "(דברים", "יט,", "יט)", "כאשר", "זמם"] ∧
     (words.drop 10).take 6 = ["אלא", "רמז", "לעדים", "זוממין", "שלוקין", "מניין"]) ∧
    (witnessRule p r true ≠ witnessRule p r false ↔ p = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

theorem secondPair (c r : Bool) :
    (inPassage «ulla» = true ∧
     (context10ap7.drop 5).take 7 = ["והצדיקו", "שנים", "והרשיעו", "שנים", "הרי", "כאן", "שבעה"] ∧
     (words.drop 43).take 7 = ["ואתו", "עדי", "אחריני", "והצדיקו", "את", "הצדיק", "דמעיקרא"] ∧
     (words.drop 50).take 3 = ["ושוינהו", "להנך", "רשעים"]) ∧
    (reassigned c r ≠ r ↔ c = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem inaction (a s : Bool) :
    ((words.drop 63).take 9 = ["מלא", "תענה", "משום", "דהוה", "ליה", "לאו", "שאין", "בו", "מעשה"]) ∧
    ((a || s) ≠ a ↔ a = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.IdentifyingTheTargetOfExoneration
