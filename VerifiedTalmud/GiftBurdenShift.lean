import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GiftBurdenShift
open Catalog

/- SOURCE: Bava Batra 153b:2–3.
MODELING: Compare Natan's present-condition presumption with Jacob's standing burden on recipients. Use proof obligations, not success in proving a claim. Jacob's further identity is unspecified. -/

def natan (p : Person) (healthy : Prop) (donorProof : Prop) (recipientProof : Prop) := p=«rabbi-natan-habavli» ∧ (donorProof ↔ healthy) ∧ (recipientProof ↔ ¬healthy)

def jacob (donorProof : Prop) (recipientProof : Prop) := ¬donorProof ∧ recipientProof

def attribution2 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "כמאן", "אזלא", "הא", "שמעתא", "דרבה", "כר'", "נתן", "דתניא", "מי", "מוציא", "מיד", "מי", "הוא", "מוציא", "מידיהן", "בלא", "ראיה", "והן", "אין", "מוציאין", "מידו", "אלא", "בראיה", "דברי", "רבי", "יעקב"]

def participant (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((attribution2.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution2.drop 10).take 1 = ["דרבה"]) else
  if p = «rabbi-yaakov-gift-burden» then decide ((attribution2.drop 30).take 2 = ["רבי", "יעקב"]) else
  false

theorem whichPartyMustProve (healthy : Prop) (donorProof : Prop) (recipientProof : Prop) : (participant «rav-huna-b-r-yehoshua» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rabbi-yaakov-gift-burden» = true) ∧
    (natan «rabbi-natan-habavli» healthy donorProof recipientProof → (donorProof ↔ ¬recipientProof)) := by
  refine ⟨by decide, ?_⟩
  unfold natan at *
  grind

theorem agreementCondition (healthy : Prop) (donorProof : Prop) (recipientProof : Prop) : (participant «rav-huna-b-r-yehoshua» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rabbi-yaakov-gift-burden» = true) ∧
    (natan «rabbi-natan-habavli» healthy donorProof recipientProof → (jacob donorProof recipientProof ↔ ¬healthy)) := by
  refine ⟨by decide, ?_⟩
  unfold natan jacob at *
  grind

end Talmud.GiftBurdenShift
