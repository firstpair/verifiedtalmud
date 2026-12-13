import VerifiedTalmud.Catalog
/-! 81a:9. Represent discernibility by positive remaining trace units. Under Rav Yosef’s sufficient condition in reply to Abaye, partial loss need not defeat permission. A single additional unit of loss first removes the sufficient condition exactly when one unit was left. No converse ruling is assumed. -/
namespace Talmud.AbayeAndTheSurvivingTrace
open Catalog

def words : List String := ["א\"ל", "אביי", "לרב", "יוסף", "ירדו", "עליה", "גשמים", "ונשטשטשו", "מהו", "א\"ל", "אם", "היה", "רישומן", "ניכר", "מותר"]

def survives (original lost : Nat) := 0 < original - lost

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (n d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 4 = ["ירדו", "עליה", "גשמים", "ונשטשטשו"] ∧
     (words.drop 10).take 5 = ["אם", "היה", "רישומן", "ניכר", "מותר"]) ∧
    (survives n d ↔ d < n) := by
  refine ⟨by decide, ?_⟩
  unfold survives
  omega

theorem consequence (n d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 5 = ["אם", "היה", "רישומן", "ניכר", "מותר"]) ∧
    ((survives n d ∧ ¬ survives n (d+1)) ↔ n = d+1) := by
  refine ⟨by decide, ?_⟩
  unfold survives
  omega

end Talmud.AbayeAndTheSurvivingTrace
