import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 48b:2-4. Rava’s statement about contaminated water is revised from timing to direct versus indirect cause.
MODEL: Compare the proposed and revised reports counterfactually, without asserting that every combination occurred.
-/
namespace Talmud.WaterDamage
open Catalog

def test (v : Person) (revised immediate direct : Prop) := v=«rava» ∧ ((revised ∧ direct) ∨ (¬revised ∧ immediate))

def attribution3 : List String := ["הניחא", "לשמואל", "דאמר", "כל", "תקלה", "בור", "הוא", "אלא", "לרב", "דאמר", "עד", "דמפקר", "ליה", "מאי", "איכא", "למימר"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution3.drop 1).take 1 = ["לשמואל"]) else
  if p = «rav» then decide ((attribution3.drop 8).take 1 = ["לרב"]) else
  false

theorem distinction (i d : Prop) :
    (participant «shmuel-(amora)» = true ∧
     participant «rav» = true) ∧
    ((test «rava» True i d ↔ test «rava» False i d) ↔ (i ↔ d)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem robust (i d : Prop) :
    (participant «shmuel-(amora)» = true ∧
     participant «rav» = true) ∧
    ((∀ r, test «rava» r i d) ↔ i ∧ d) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; have p:=h True; have q:=h False; simp [test] at p q; exact ⟨q,p⟩
  · intro h r; simp [test,h.1,h.2]; grind

end Talmud.WaterDamage
