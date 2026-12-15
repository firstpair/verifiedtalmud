import VerifiedTalmud.Catalog
/-! 111a:1. The three words God, faithful King: one word for each letter of amen. Rabbi Ḥanina, taken as Rabbi Ḥanina bar Ḥama by the project’s convention for plain Rabbi Ḥanina in the Bavli; anyone the model marks as the explainer is he. -/
namespace Talmud.AmenGodFaithfulKing
open Catalog

def words : List String := ["מאי", "אמן", "א\"ר", "חנינא", "אל", "מלך", "נאמן"]

abbrev amenWords : List String := ["El", "Melekh", "Neeman"]
abbrev explainsAmen (p : Person) : Bool := decide (p = «rabbi-chanina-b-chama»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 1 = ["חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 4).take 3 = ["אל", "מלך", "נאמן"]) ∧
    (amenWords.length = 3 ∧ amenWords.head? = some "El") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 2 = ["מאי", "אמן"]) ∧
    (∀ p : Person, explainsAmen p = true → p = «rabbi-chanina-b-chama») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.AmenGodFaithfulKing
