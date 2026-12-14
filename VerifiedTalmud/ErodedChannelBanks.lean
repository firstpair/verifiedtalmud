import VerifiedTalmud.Catalog
/-! 99b:6–7. Let f be the soil of the adjoining field and e the amount needed for the banks, in one measure. The second flag marks the presumption that the banks eroded into that field. Rav Pappa objects that the water may have carried the soil elsewhere. -/
namespace Talmud.ErodedChannelBanks
open Catalog

def paragraph6 : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "אמת", "המים", "שכלו", "אגפיה", "מתקנה", "מאותה", "שדה", "בידוע", "שלא", "כלו", "אגפיה", "אלא", "באותה", "שדה"]
def paragraph7 : List String := ["מתקיף", "לה", "רב", "פפא", "ולימא", "ליה", "מייך", "אשפלוה", "לארעיך", "אלא", "אמר", "רב", "פפא", "שעל", "מנת", "כן", "קבל", "עליו", "בעל", "השדה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayTake (agreed presumedLocal : Bool) := agreed || presumedLocal

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-pappa» then decide ((words.drop 22).take 1 = ["פפא"]) else
  false

theorem textualCase (e f : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 9).take 3 = ["מתקנה", "מאותה", "שדה"]) ∧
    (e ≤ f → (f - e) + e = f) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 32).take 7 = ["שעל", "מנת", "כן", "קבל", "עליו", "בעל", "השדה:"]) ∧
    (mayTake a false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ErodedChannelBanks
