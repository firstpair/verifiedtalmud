import VerifiedTalmud.Catalog
import VerifiedTalmud.MistakenBetrothalException
/-! 52a:16. The first twenty-one words repeat the earlier report from Rav Yehuda through Shmuel in Rabbi Yishmael’s name. The shared comparison identifies exactly where the additional exception changes the result. If the two readings give different answers in a case, varying the coercion flag under the extended rule cannot change its answer. This follows by combining both results for the parallel passage. -/
namespace Talmud.YishmaelsExceptionInNiddah
open Catalog

def words : List String := ["דאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "ישמעאל", "(במדבר", "ה,", "יג)", "והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת", "ויש", "לך", "אחרת", "שאע\"פ", "שלא", "נתפשה", "מותרת", "ואיזו", "זו", "שקדושיה", "קדושי", "טעות", "שאע\"פ", "שבנה", "מורכב", "על", "כתפה", "ממאנת", "והולכת", "לה"]

open MistakenBetrothalException

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 10 = ["והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת", "ויש", "לך", "אחרת"]) ∧
    (words.take 21 = (MistakenBetrothalException.words.drop 3).take 21 ∧ (ordinary c ≠ extended c m ↔ c = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(MistakenBetrothalException.textualCase c m).2⟩

theorem consequence (c m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 25).take 5 = ["ואיזו", "זו", "שקדושיה", "קדושי", "טעות"]) ∧
    (ordinary c ≠ extended c m → extended true m = extended false m) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact (MistakenBetrothalException.consequence m).2.mpr (((MistakenBetrothalException.textualCase c m).2.mp h).2)

end Talmud.YishmaelsExceptionInNiddah
