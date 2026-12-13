import VerifiedTalmud.Catalog
/-! Sanhedrin 103b:17. Treat the speaker and the source as two fields in the attribution. -/
namespace Talmud.HospitalityVoices
open Catalog

def received : List String := ["גדולה", "לגימה", "שהרחיקה", "שתי", "משפחות", "מישראל"]
def personal : List String := ["מרחקת", "את", "הקרובים", "ומקרבת", "את", "הרחוקים"]

def attribution (speaker source : Person) (words : List String) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ ((source = «rabbi-yose-b-kisma» ∧ words = received) ∨ (source = «rabbi-yochanan-b-napacha» ∧ words = personal))
theorem reported (p q : Person) (w : List String) (h : attribution p q w) :
    (p ≠ q ↔ w = received) ∧ (p = q ↔ w = personal) := by
  rcases h with ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> decide
theorem source (p : Person) : attribution «rabbi-yochanan-b-napacha» p received ↔ p = «rabbi-yose-b-kisma» := by
  simp [attribution,show received ≠ personal by decide]
theorem reversal : personal.take 3 = ["מרחקת","את","הקרובים"] ∧
    personal.drop 3 = ["ומקרבת","את","הרחוקים"] := by decide

end Talmud.HospitalityVoices
