import VerifiedTalmud.Catalog
/-! 4a:13–14. The first flag marks a permanent nazirite as opposed to a Samson nazirite, the second hair grown heavy. Only then may he lighten it with a razor, bringing three animals. He may not lighten his hair, and if he becomes impure he brings no offering of impurity, while a permanent nazirite does. -/
namespace Talmud.PermanentNaziriteAndSamsonNazirite
open Catalog

def paragraph13 : List String := ["מתני׳", "מה", "בין", "נזיר", "עולם", "לנזיר", "שמשון", "נזיר", "עולם", "הכביד", "שערו", "מיקל", "בתער", "ומביא", "שלש", "בהמות", "ואם", "נטמא", "מביא", "קרבן", "טומאה"]
def paragraph14 : List String := ["נזיר", "שמשון", "הכביד", "שערו", "אינו", "מיקל", "ואם", "נטמא", "אינו", "מביא", "קרבן", "טומאה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayTrim (permanent hairHeavy : Bool) : Bool := permanent && hairHeavy
abbrev impurityOffering (samsonType impure : Bool) : Bool := impure && !samsonType

def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((words.drop 5).take 3 = ["לנזיר", "שמשון", "נזיר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «samson» = true ∧
     (words.drop 9).take 4 = ["הכביד", "שערו", "מיקל", "בתער"]) ∧
    (mayTrim true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (i h : Bool) :
    (inPassage «samson» = true ∧
     (words.drop 25).take 7 = ["אינו", "מיקל", "ואם", "נטמא", "אינו", "מביא", "קרבן"]) ∧
    (impurityOffering true i = false ∧ impurityOffering false true = true ∧ mayTrim false h = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases h <;> decide

end Talmud.PermanentNaziriteAndSamsonNazirite
