import VerifiedTalmud.Catalog
/-! 10b:11. For the flute and cymbal the indicators record the reported pleasant sound with each alteration present or removed. Removing the gold restores the flute’s sound regardless of the cymbal’s condition. In the two comparisons in this account, both original sounds are recovered together exactly when neither alteration remains. -/
namespace Talmud.TwoTempleSoundsRestored
open Catalog

def words : List String := ["ת\"ר", "אבוב", "היה", "במקדש", "חלק", "היה", "דק", "היה", "של", "קנה", "היה", "ומימות", "משה", "היה", "צוה", "המלך", "וציפוהו", "זהב", "ולא", "היה", "קולו", "ערב", "נטלו", "את", "צפויו", "והיה", "קולו", "ערב", "כמות", "שהיה", "צלצול", "היה", "במקדש", "של", "נחושת", "היה", "והיה", "קולו", "ערב", "ונפגם", "ושלחו", "חכמים", "והביאו", "אומנין", "מאלכסנדריא", "של", "מצרים", "ותקנוהו", "ולא", "היה", "קולו", "ערב", "נטלו", "את", "תיקונו", "והיה", "קולו", "ערב", "כמות", "שהיה"]

def changes (gold repair : Bool) := (!gold, !repair)

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 12).take 1 = ["משה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 1).take 3 = ["אבוב", "היה", "במקדש"] ∧
     (words.drop 11).take 3 = ["ומימות", "משה", "היה"] ∧
     (words.drop 16).take 6 = ["וציפוהו", "זהב", "ולא", "היה", "קולו", "ערב"] ∧
     (words.drop 22).take 6 = ["נטלו", "את", "צפויו", "והיה", "קולו", "ערב"]) ∧
    ((changes false r).1 = true ∧ (changes true r).1 = false ∧ (changes false r).2 = (changes true r).2) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g r : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 22).take 8 = ["נטלו", "את", "צפויו", "והיה", "קולו", "ערב", "כמות", "שהיה"] ∧
     (words.drop 52).take 8 = ["נטלו", "את", "תיקונו", "והיה", "קולו", "ערב", "כמות", "שהיה"]) ∧
    (changes g r = (true,true) ↔ g = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.TwoTempleSoundsRestored
