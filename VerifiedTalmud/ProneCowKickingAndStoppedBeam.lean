import VerifiedTalmud.Catalog
/-! 32a:10–11. The first flag says the kicking cow was lying down, the second that the kicked cow was lying down. The owner of the walking cow that kicked a prone one is exempt; the owner of a prone cow that kicked a walking one is liable. The first flag says the beam carrier walked first, the second that the one in front stopped. With the beam in front, its carrier is liable only if he stopped, and that case is treated as a prone cow kicking a walking one; the model checks that the two rulings coincide. -/
namespace Talmud.ProneCowKickingAndStoppedBeam
open Catalog

def paragraph10 : List String := ["היה", "בעל", "קורה", "ראשון", "כו':", "אמר", "ריש", "לקיש", "שתי", "פרות", "ברה\"ר", "אחת", "רבוצה", "ואחת", "מהלכת", "בעטה", "מהלכת", "ברבוצה", "פטורה", "רבוצה", "במהלכת", "חייבת"]
def paragraph11 : List String := ["לימא", "מסייע", "ליה", "היה", "בעל", "קורה", "ראשון", "ובעל", "חבית", "אחרון", "נשברה", "חבית", "בקורה", "פטור", "ואם", "עמד", "בעל", "קורה", "חייב", "והא", "הכא", "דכרבוצה", "במהלכת", "דמי", "וקתני", "חייב"]

def words : List String := paragraph10 ++ paragraph11
abbrev cowOwnerLiable (kickerProne victimProne : Bool) := kickerProne && !victimProne
abbrev beamLiable (beamFirst frontStopped : Bool) := if beamFirst then frontStopped else !frontStopped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 5 = ["אמר", "ריש", "לקיש", "שתי", "פרות"]) else
  false

theorem textualCase (k v : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 4 = ["בעטה", "מהלכת", "ברבוצה", "פטורה"]) ∧
    (cowOwnerLiable k v = true ↔ k = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 36).take 5 = ["ואם", "עמד", "בעל", "קורה", "חייב"]) ∧
    (beamLiable true s = cowOwnerLiable s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ProneCowKickingAndStoppedBeam
