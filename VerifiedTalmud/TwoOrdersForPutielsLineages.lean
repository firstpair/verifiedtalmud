import VerifiedTalmud.Catalog
/-! 110a:1. True denotes descent from Joseph and false descent from Yitro for each of the mother’s parents in this two-line proposal. Both choices for the grandfather admit a unique complementary choice. Putiel is the name in the supporting citation. -/
namespace Talmud.TwoOrdersForPutielsLineages
open Catalog

def words : List String := ["אלא", "אי", "אבוה", "דאמיה", "מיוסף", "אמה", "דאמיה", "מיתרו", "אי", "אבוה", "דאמיה", "מיתרו", "אמה", "דאמיה", "מיוסף", "דיקא", "נמי", "דכתיב", "מבנות", "פוטיאל", "תרתי", "שמע", "מינה"]

abbrev lineage74 (father mother : Bool) := (father && !mother) || (!father && mother)

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 4).take 1 = ["מיוסף"]) else
  if p = «yitro» then decide ((words.drop 7).take 1 = ["מיתרו"]) else
  if p = «putiel» then decide ((words.drop 19).take 1 = ["פוטיאל"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «yitro» = true ∧
     inPassage «putiel» = true ∧
     (words.drop 1).take 7 = ["אי", "אבוה", "דאמיה", "מיוסף", "אמה", "דאמיה", "מיתרו"] ∧
     (words.drop 8).take 7 = ["אי", "אבוה", "דאמיה", "מיתרו", "אמה", "דאמיה", "מיוסף"]) ∧
    (lineage74 f m = lineage74 m f ∧ (lineage74 f m = true ↔ f ≠ m)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «yitro» = true ∧
     inPassage «putiel» = true ∧
     (words.drop 15).take 8 = ["דיקא", "נמי", "דכתיב", "מבנות", "פוטיאל", "תרתי", "שמע", "מינה"]) ∧
    (lineage74 f (!f) = true ∧ lineage74 f f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoOrdersForPutielsLineages
