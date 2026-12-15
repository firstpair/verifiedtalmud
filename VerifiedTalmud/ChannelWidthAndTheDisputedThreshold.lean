import VerifiedTalmud.Catalog
/-! 87b:8–9. Measure the channel itself and assign no contribution to the banks. Hold other conditions fixed. Use a hypothetical smaller minimum to locate the disputed interval without assigning it to any particular tanna. -/
namespace Talmud.ChannelWidthAndTheDisputedThreshold
open Catalog

def paragraph8 : List String := ["ההיא", "זעירי", "אמרה", "ולזעירי", "קשיא", "הא"]
def paragraph9 : List String := ["זעירי", "מוקים", "לה", "באמת", "המים", "גופה", "ורב", "דימי", "תנאי", "היא"]

def words : List String := paragraph8 ++ paragraph9
abbrev channelQualifies (width bank minimum : Nat) : Prop := minimum ≤ width + 0 * bank

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 1).take 1 = ["זעירי"]) else
  if p = «rav-dimi» then decide ((words.drop 12).take 2 = ["ורב", "דימי"]) else
  false

theorem textualCase (w b c m : Nat) :
    (inPassage «zeiri» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 0).take 3 = ["ההיא", "זעירי", "אמרה"] ∧
     (words.drop 6).take 6 = ["זעירי", "מוקים", "לה", "באמת", "המים", "גופה"]) ∧
    (channelQualifies w b m ↔ channelQualifies w c m) := by
  refine ⟨by decide, ?_⟩
  simp [channelQualifies]

theorem consequence (w b m : Nat) :
    (inPassage «zeiri» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 12).take 4 = ["ורב", "דימי", "תנאי", "היא"]) ∧
    (channelQualifies w b m ∧ ¬ channelQualifies w b 4 ↔ m ≤ w ∧ w < 4) := by
  refine ⟨by decide, ?_⟩
  simp [channelQualifies]

end Talmud.ChannelWidthAndTheDisputedThreshold
