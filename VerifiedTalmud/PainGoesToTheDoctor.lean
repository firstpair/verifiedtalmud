import VerifiedTalmud.Catalog
/-! 46b:6. The flags mark that the rule follows from reasoning and that a verse states it. Rav Ashi: what reasoning yields needs no verse. The flags mark the claimant and the party in possession. One in pain goes to the doctor: the claimant, not the possessor, must bring proof. -/
namespace Talmud.PainGoesToTheDoctor
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אשי", "הא", "למה", "לי", "קרא", "סברא", "הוא", "דכאיב", "ליה", "כאיבא", "אזיל", "לבי", "אסיא"]

abbrev needsVerse (derivableByReason explicitVerse : Bool) : Bool := !derivableByReason && explicitVerse
abbrev bringsProof (claimant inPossession : Bool) : Bool := claimant && !inPossession

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 8 = ["מתקיף", "לה", "רב", "אשי", "הא", "למה", "לי", "קרא"]) ∧
    (needsVerse true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 6 = ["דכאיב", "ליה", "כאיבא", "אזיל", "לבי", "אסיא"]) ∧
    (bringsProof c p = true → c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.PainGoesToTheDoctor
