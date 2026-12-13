import VerifiedTalmud.Catalog
/-! 74a:13. In the teaching reported in Rabbi Yishmael’s name, mistaken betrothal supplies the additional ground for permission precisely in the case outside the coercion exception. For a betrothal made in error, changing the coercion condition leaves the reported outcome unchanged. Conversely, in this comparison that invariance identifies the exceptional ground. -/
namespace Talmud.MistakenBetrothalException
open Catalog

def words : List String := ["לאפוקי", "מהאי", "תנא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "ישמעאל", "(במדבר", "ה,", "יג)", "והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת", "ויש", "לך", "אחרת", "שאף", "על", "פי", "שלא", "נתפשה", "מותרת", "ואיזו", "זו", "שקידושיה", "קידושי", "טעות", "שאפילו", "בנה", "מורכב", "על", "כתיפה"]

def ordinary (coerced : Bool) := coerced
def extended (coerced mistaken : Bool) := coerced || mistaken

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 9).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 7 = ["והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת"] ∧
     (words.drop 21).take 9 = ["ויש", "לך", "אחרת", "שאף", "על", "פי", "שלא", "נתפשה", "מותרת"] ∧
     (words.drop 32).take 3 = ["שקידושיה", "קידושי", "טעות"]) ∧
    (ordinary c ≠ extended c m ↔ c = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 32).take 8 = ["שקידושיה", "קידושי", "טעות", "שאפילו", "בנה", "מורכב", "על", "כתיפה"]) ∧
    (extended true m = extended false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MistakenBetrothalException
