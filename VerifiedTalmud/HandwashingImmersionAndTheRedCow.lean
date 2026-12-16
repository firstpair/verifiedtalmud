import VerifiedTalmud.Catalog
/-! 2:5:1. Among the five listed categories the first three share handwashing. Sancta require immersion and the final clause poses a separate issue about the body. Compare sancta with the red cow case for impure hands. Only the latter is assigned the explicit extension to the body here. -/
namespace Talmud.HandwashingImmersionAndTheRedCow
open Catalog

def words : List String := ["משנה:", "נוֹטְלִין", "לַיָּדַיִם", "לַחוּלִין", "וְלַמַּעֲשֵׂר", "וְלַתְּרוּמָה.", "וְלַקּוֹדֶשׁ", "מַטְבִּילִין.", "וְלַחַטָּאת", "אִם", "נִיטְמְאוּ", "יָדָיו", "נִיטְמָא", "גּוּפוֹ:"]

inductive Food1029 where
  | ordinary | tithe | heave | sancta | redCow
  deriving DecidableEq
open Food1029
def wash1029 : Food1029 → Bool
  | ordinary | tithe | heave => true
  | _ => false
abbrev extends1029 (k : Food1029) (hands : Bool) := k = redCow ∧ hands = true

theorem textualCase (k : Food1029) :
    ((words.drop 1).take 7 = ["נוֹטְלִין", "לַיָּדַיִם", "לַחוּלִין", "וְלַמַּעֲשֵׂר", "וְלַתְּרוּמָה.", "וְלַקּוֹדֶשׁ", "מַטְבִּילִין."]) ∧
    (wash1029 k = true ↔ k = ordinary ∨ k = tithe ∨ k = heave) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Food1029) :
    ((words.drop 8).take 6 = ["וְלַחַטָּאת", "אִם", "נִיטְמְאוּ", "יָדָיו", "נִיטְמָא", "גּוּפוֹ:"]) ∧
    (wash1029 k = false ∧ ¬ extends1029 k true ↔ k = sancta) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.HandwashingImmersionAndTheRedCow
