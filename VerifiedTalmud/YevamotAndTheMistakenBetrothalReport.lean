import VerifiedTalmud.Catalog
import VerifiedTalmud.YishmaelsExceptionInNiddah
/-! 100b:19. The report attributed to Rabbi Yishmael shares its first eighteen words after the introduction with Niddah. The corresponding rule in the linked proof therefore has the same contrast in this reconstruction. If the two possible coercion settings yield different answers under the extended test, the ordinary and extended rules cannot themselves diverge. This is the contrapositive of the Niddah consequence. -/
namespace Talmud.YevamotAndTheMistakenBetrothalReport
open Catalog

def words : List String := ["משכחת", "לה", "בקידושי", "טעות", "וכדרב", "יהודה", "אמר", "שמואל", "דאמר", "רב", "יהודה", "אמר", "שמואל", "משום", "רבי", "ישמעאל", "(במדבר", "ה,", "יג)", "והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת"]

open MistakenBetrothalException

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 14).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 4 = ["וכדרב", "יהודה", "אמר", "שמואל"] ∧
     (words.drop 19).take 7 = ["והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת"]) ∧
    (words.drop 8 = YishmaelsExceptionInNiddah.words.take 18 ∧ (ordinary c ≠ extended c m ↔ c = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(YishmaelsExceptionInNiddah.textualCase c m).2.2⟩

theorem consequence (c m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["משכחת", "לה", "בקידושי", "טעות"] ∧
     (words.drop 23).take 3 = ["הא", "נתפשה", "מותרת"]) ∧
    (extended true m ≠ extended false m → ordinary c = extended c m) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact Classical.byContradiction fun hdiff => h ((YishmaelsExceptionInNiddah.consequence c m).2 hdiff)

end Talmud.YevamotAndTheMistakenBetrothalReport
