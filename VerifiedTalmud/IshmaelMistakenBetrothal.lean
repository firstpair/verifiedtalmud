import VerifiedTalmud.Catalog
/-! 51b:15. Restrict to the general case and the exception for mistaken betrothal in this report. Hold other grounds and exceptions outside the comparison. With mistaken betrothal fixed, switching the general condition cannot undo the stated exception. -/
namespace Talmud.IshmaelMistakenBetrothal
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "ישמעאל", "והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת", "ויש", "לה", "אחרת", "שאע\"פ", "שלא", "נתפשה", "מותרת", "ואיזו", "זו", "שקידושיה", "קדושי", "טעות", "שאפי'", "בנה", "מורכב", "על", "כתיפה", "ממאנת", "והולכת", "לה"]

abbrev permitted (compelled mistake : Bool) := compelled || mistake

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "ישמעאל"] ∧
     (words.drop 22).take 5 = ["ואיזו", "זו", "שקידושיה", "קדושי", "טעות"]) ∧
    (permitted c m ≠ c ↔ c = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 8 = ["שאפי'", "בנה", "מורכב", "על", "כתיפה", "ממאנת", "והולכת", "לה"]) ∧
    (permitted c true = true ∧ permitted (!c) true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.IshmaelMistakenBetrothal
