import VerifiedTalmud.Catalog
/-! 42b:19. The question concerns damages for a woman, compared with ransom, where Rabbi Akiva assigns the payment to her heirs: on his view damages, too, would go to her heirs. “Did Rabbi Akiva not say so with regard to damages?” Without Rabbi Akiva’s view the payment is not assigned to her heirs on this ground. -/
namespace Talmud.AkivaOnDamagesToAWife
open Catalog

def words : List String := ["ובנזקין", "לא", "אמר", "ר\"ע"]

abbrev paidToHerHeirs (akivaView damages : Bool) : Bool := akivaView && damages

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 1 = ["ובנזקין"]) ∧
    (paidToHerHeirs true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 2 = ["לא", "אמר"]) ∧
    (paidToHerHeirs false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AkivaOnDamagesToAWife
