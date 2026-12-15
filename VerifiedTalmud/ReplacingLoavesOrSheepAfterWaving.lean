import VerifiedTalmud.Catalog
/-! 46b:1–3. Assume waving does not create an inseparable bond. New sheep have not been waved, regardless of the separate status of the loaves. Compare the two possible answers without resolving whether replacement loaves must be waved with the original sheep. -/
namespace Talmud.ReplacingLoavesOrSheepAfterWaving
open Catalog

def paragraph1 : List String := ["אבדו", "כבשים", "אבדו", "כבשים", "אבד", "הלחם"]
def paragraph2 : List String := ["ואם", "תמצא", "לומר", "תנופה", "אינה", "עושה", "זיקה", "הביא", "לחם", "וכבשים", "והונפו", "ואבד", "הלחם", "והביא", "לחם", "אחר", "אותו", "הלחם", "טעון", "תנופה", "או", "אינו", "טעון", "תנופה"]
def paragraph3 : List String := ["אבדו", "כבשים", "לא", "תיבעי", "לך", "דודאי", "בעי", "תנופה", "כי", "תיבעי", "לך", "אבד", "הלחם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev waveAgain (newSheep newBread breadIndependent : Bool) := newSheep || (newBread && breadIndependent)

theorem textualCase (b d : Bool) :
    ((words.drop 6).take 7 = ["ואם", "תמצא", "לומר", "תנופה", "אינה", "עושה", "זיקה"] ∧
     (words.drop 30).take 8 = ["אבדו", "כבשים", "לא", "תיבעי", "לך", "דודאי", "בעי", "תנופה"]) ∧
    (waveAgain true b d = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (s b : Bool) :
    ((words.drop 38).take 5 = ["כי", "תיבעי", "לך", "אבד", "הלחם"]) ∧
    (waveAgain s b true ≠ waveAgain s b false ↔ s = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.ReplacingLoavesOrSheepAfterWaving
