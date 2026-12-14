import VerifiedTalmud.Catalog
/-! 31b:8. The first flag says the wind is the east wind of the verse, the second that it forms furrows in the sea. Rav Yehuda explains “ḥarishit” as such a wind. The first flag says he reads the word from “plowing”, the second that the wind makes furrows. The reading rests on both. -/
namespace Talmud.EastWindThatPlowsTheSea
open Catalog

def words : List String := ["(יונה", "ד,", "ח)", "ויהי", "כזרוח", "השמש", "וימן", "אלהים", "רוח", "קדים", "חרישית", "מאי", "חרישית", "אמר", "רב", "יהודה", "בשעה", "שמנשבת", "עושה", "תלמים", "תלמים", "בים"]

abbrev plowingWind (eastWind furrowsSea : Bool) := eastWind && furrowsSea
abbrev readsHarishit (fromHoreshet furrows : Bool) := fromHoreshet && furrows

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 4 = ["אמר", "רב", "יהודה", "בשעה"]) else
  false

theorem textualCase (e f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 5 = ["וימן", "אלהים", "רוח", "קדים", "חרישית"]) ∧
    (plowingWind e f = true ↔ e = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

theorem consequence (h f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 16).take 6 = ["בשעה", "שמנשבת", "עושה", "תלמים", "תלמים", "בים"]) ∧
    (readsHarishit h f = true ↔ h = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.EastWindThatPlowsTheSea
