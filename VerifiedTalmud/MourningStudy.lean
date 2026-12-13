import VerifiedTalmud.Catalog
/-! 103b:1–3. Count day and night as two slots per date. After thirty dates one slot goes to study and the other to eulogy. The year length stays a parameter. -/
namespace Talmud.MourningStudy
open Catalog

def study (teacher : Person) (days : Nat) := if teacher = «rabi» then days - 30 else 0
def eulogies (days : Nat) := 2 * min days 30 + (days - 30)
theorem partition (d : Nat) : study «rabi» d + eulogies d = 2 * d := by
  simp [study,eulogies]; omega
theorem difference (d : Nat) (h : 30 ≤ d) : eulogies d = study «rabi» d + 60 := by
  simp [study,eulogies]; omega
theorem resumed (d t : Nat) (h : 30 ≤ d) :
    study «rabi» (d+t) - study «rabi» d = t ∧ eulogies (d+t) - eulogies d = t := by
  simp [study,eulogies]; omega

end Talmud.MourningStudy
