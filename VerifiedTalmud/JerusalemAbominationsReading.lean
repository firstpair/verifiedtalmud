import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25b:9. A true flag means following the position ascribed to Rabbi Eliezer in the story that follows. The ruling is stated to exclude that position. The model has only these two alternatives. -/
namespace Talmud.JerusalemAbominationsReading
open Catalog

def words : List String := ["(יחזקאל", "טז,", "ב)", "הודע", "את", "ירושלם", "את", "תועבותיה", "נקרא", "ומתרגם", "פשיטא", "לאפוקי", "מדרבי", "אליעזר", "דתניא", "מעשה", "באדם", "אחד", "שהיה", "קורא", "למעלה", "מרבי", "אליעזר", "הודע", "את", "ירושלם", "את", "תועבותיה", "אמר", "לו", "עד", "שאתה", "בודק", "בתועבות", "ירושלים", "צא", "ובדוק", "בתועבות", "אמך", "בדקו", "אחריו", "ומצאו", "בו", "שמץ", "פסול:"]

abbrev read (followsEliezer : Bool) := !followsEliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["מרבי", "אליעזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 0).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (e : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 7 = ["הודע", "את", "ירושלם", "את", "תועבותיה", "נקרא", "ומתרגם"]) ∧
    (read e = true ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 3 = ["לאפוקי", "מדרבי", "אליעזר"]) ∧
    (read e ≠ read (!e))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.JerusalemAbominationsReading
