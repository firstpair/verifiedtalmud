import VerifiedTalmud.Catalog
/-! 50b:8. Rabbi Yaakov bar Idi distinguishes a reported opinion about maintenance from movable property from its application. The stricter evidentiary test changes the outcome exactly for a reported view without an instance of practice. Under this distinction, absence of a practical precedent is compatible both with a reported view and with its absence. One cannot recover the opinion from the precedent flag. -/
namespace Talmud.YaakovBarIdiAndTheUnappliedOpinion
open Catalog

def words : List String := ["רבי", "אמי", "ורבי", "אסי", "סבור", "למיזן", "ממטלטלי", "אמר", "להו", "רבי", "יעקב", "בר", "אידי", "מילתא", "דר'", "יוחנן", "ור\"ל", "לא", "עבדו", "בה", "עובדא", "אתון", "עבדין", "בה", "עובדא"]

def precedent (opinion acted : Bool) := opinion && acted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 9).take 4 = ["רבי", "יעקב", "בר", "אידי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 1 = ["ור\"ל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 3 = ["סבור", "למיזן", "ממטלטלי"] ∧
     (words.drop 17).take 4 = ["לא", "עבדו", "בה", "עובדא"] ∧
     (words.drop 21).take 4 = ["אתון", "עבדין", "בה", "עובדא"]) ∧
    (precedent a b ≠ a ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 6 = ["אמר", "להו", "רבי", "יעקב", "בר", "אידי"] ∧
     (words.drop 17).take 4 = ["לא", "עבדו", "בה", "עובדא"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ x, f (precedent x false) = x) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true).symm.trans (h false); contradiction

end Talmud.YaakovBarIdiAndTheUnappliedOpinion
