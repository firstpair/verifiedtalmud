import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12b:5. Use the five written forms in Avodah Zarah, counting the first prefixed mem. The first transition removes two letters and all remaining transitions remove one. This is a test of the wording only. If one term is inserted between the first two words and exactly the first letter falls away at every step, the new term is forced. Compare the resulting sequence with the version in Pesachim. -/
namespace Talmud.TheShorterSequenceOfShavrirei
open Catalog

def words : List String := ["ת\"ר", "לא", "ישתה", "אדם", "מים", "בלילה", "ואם", "שתה", "דמו", "בראשו", "מפני", "הסכנה", "מאי", "סכנה", "סכנת", "שברירי", "ואם", "צחי", "מאי", "תקנתיה", "אי", "איכא", "אחרינא", "בהדיה", "ליתרייה", "ולימא", "ליה", "צחינא", "מיא", "ואי", "לא", "נקרקש", "בנכתמא", "אחצבא", "ונימא", "איהו", "לנפשיה", "פלניא", "בר", "פלניתא", "אמרה", "לך", "אימך", "אזדהר", "משברירי", "ברירי", "רירי", "ירי", "רי", "בכסי", "חיורי:"]


def recital := (words.drop 44).take 5
def letters := recital.map String.toList
def losesOne : List (List Char) → Bool
  | x :: y :: xs => decide (x.drop 1 = y) && losesOne (y :: xs)
  | _ => true

def inPassage (p : Person) : Bool :=
  if p = «shavrirei» then decide ((words.drop 14).take 2 = ["סכנת", "שברירי"]) else
  false

theorem firstStep :
    (inPassage «shavrirei» = true ∧
     (words.drop 14).take 2 = ["סכנת", "שברירי"] ∧
     (words.drop 44).take 5 = ["משברירי", "ברירי", "רירי", "ירי", "רי"]) ∧
    (letters.map List.length = [7,5,4,3,2] ∧ losesOne letters = false ∧ losesOne (letters.drop 1) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem restoringOneForm (w : List Char) :
    (inPassage «shavrirei» = true ∧
     (words.drop 43).take 8 = ["אזדהר", "משברירי", "ברירי", "רירי", "ירי", "רי", "בכסי", "חיורי:"]) ∧
    (losesOne (letters.take 1 ++ [w] ++ letters.drop 1) = true ↔ w = "שברירי".toList) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have a : letters.take 1 = ["משברירי".toList] := by decide
    rw [a] at h
    simp only [List.cons_append, List.nil_append] at h
    rw [losesOne] at h
    have hw : "משברירי".toList.drop 1 = w := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    exact hw.symm.trans (by decide)
  · rintro rfl
    decide

end Talmud.TheShorterSequenceOfShavrirei
