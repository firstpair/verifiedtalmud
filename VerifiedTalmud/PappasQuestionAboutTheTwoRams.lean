import VerifiedTalmud.Catalog
/-! 79a:14. Rav Pappa’s question singles out the more common nazirite’s ram. Treating the inaugural ram as the original instance reverses the selection made by frequency. -/
namespace Talmud.PappasQuestionAboutTheTwoRams
open Catalog

def words : List String := ["שחטה", "שלא", "לשמה", "[וכו']:", "אמר", "רב", "פפא", "שבק", "תנא", "דידן", "איל", "נזיר", "דשכיח", "ונקיט", "איל", "המילואים", "ותנא", "דידן", "עיקר", "מילתא", "נקט:"]

inductive Ram where | nazirite | inauguration deriving DecidableEq
abbrev choose (byFrequency : Bool) := if byFrequency then Ram.nazirite else Ram.inauguration

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 7).take 6 = ["שבק", "תנא", "דידן", "איל", "נזיר", "דשכיח"]) ∧
    (choose true = .nazirite) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 8 = ["ונקיט", "איל", "המילואים", "ותנא", "דידן", "עיקר", "מילתא", "נקט:"]) ∧
    (choose false = .inauguration ∧ choose false ≠ choose true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappasQuestionAboutTheTwoRams
