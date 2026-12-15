import VerifiedTalmud.Catalog
/-! 41b:22. Ravin came from Eretz Yisrael and explained the passage in the name of Rabbi Yonatan, here the Amora. The first flag says it came with Ravin from Eretz Yisrael, the second that he gave it in Rabbi Yonatan’s name; both are stated here. -/
namespace Talmud.RavinExplainedItForRabbiYonatan
open Catalog

def words : List String := ["כי", "אתא", "רבין", "פירשה", "משמיה", "דרבי", "יונתן"]

abbrev transmits (teller source : Person) : Bool := decide (teller = «ravin») && decide (source = «rabbi-yonatan»)
abbrev arrivals (fromIsrael explained : Bool) : Bool := fromIsrael && explained

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 6).take 1 = ["יונתן"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 0).take 3 = ["כי", "אתא", "רבין"]) ∧
    (transmits «ravin» «rabbi-yonatan» = true ∧ transmits «rabbi-yonatan» «ravin» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 3).take 4 = ["פירשה", "משמיה", "דרבי", "יונתן"]) ∧
    (arrivals a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavinExplainedItForRabbiYonatan
