import VerifiedTalmud.Catalog
/-! 45b:15. The first flag marks two who ate together, the second that both are learned. Abaye’s tradition, supported by the baraita, applies the mitzva to separate when both are learned. The first flag marks a learned person who blesses, the second that the listener is learned too. The learned one blesses and the unlearned one fulfils his obligation by hearing. -/
namespace Talmud.TwoScribesWhoAteTogether
open Catalog

def words : List String := ["אמר", "אביי", "נקיטינן", "שנים", "שאכלו", "כאחת", "מצוה", "ליחלק", "תניא", "נמי", "הכי", "שנים", "שאכלו", "כאחת", "מצוה", "ליחלק", "במה", "דברים", "אמורים", "כששניהם", "סופרים", "אבל", "אחד", "סופר", "ואחד", "בור", "סופר", "מברך", "ובור", "יוצא:"]

abbrev mitzvaToSplit (ateTogether bothScholars : Bool) := ateTogether && bothScholars
abbrev ignoramusFulfils (blesserScholar listenerScholar : Bool) := blesserScholar && !listenerScholar

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["שנים", "שאכלו", "כאחת", "מצוה", "ליחלק"]) ∧
    (mitzvaToSplit true true = true ∧ mitzvaToSplit true false = false ∧ mitzvaToSplit false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 7 = ["אבל", "אחד", "סופר", "ואחד", "בור", "סופר", "מברך"]) ∧
    (ignoramusFulfils true false = true ∧ ignoramusFulfils true true = false ∧ ignoramusFulfils false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoScribesWhoAteTogether
