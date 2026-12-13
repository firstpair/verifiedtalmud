import VerifiedTalmud.Catalog
/-! 7:5:1–3. Treat rooting, one-third growth and complete drying as ordered stages. Consider grain only in the case of prohibited mixing. Use the two readings attributed as support for the two teachers. -/
namespace Talmud.GrainThreshold
open Catalog

def growth : List String := ["מִשֶּׁתַּשְׁלִישׁ", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן."]
def rooting : List String := ["מִשֶּׁתַּשְׁרִישׁ", "מְסַיְיעָא", "לְרִבִּי", "הוֹשַׁעְיָא."]

def active (p : Person) (root third dry now : Nat) :=
  (if p = «rabbi-yochanan-b-napacha» then third else root) ≤ now ∧ now < dry
theorem subset (r t d n : Nat) (earlier : r ≤ t) (u : active «rabbi-yochanan-b-napacha» r t d n) :
    active «rabbi-oshaya» r t d n := by
  simp [active,show «rabbi-oshaya» ≠ «rabbi-yochanan-b-napacha» by decide] at *; omega
theorem interval (r t d n : Nat) (h : t ≤ d) :
    active «rabbi-oshaya» r t d n ∧ ¬active «rabbi-yochanan-b-napacha» r t d n ↔ r ≤ n ∧ n < t := by
  simp [active,show «rabbi-oshaya» ≠ «rabbi-yochanan-b-napacha» by decide]; omega
theorem detectable (r t d : Nat) (h : t ≤ d) :
    (∃ n, active «rabbi-oshaya» r t d n ∧ ¬active «rabbi-yochanan-b-napacha» r t d n) ↔ r < t := by
  simp only [interval r t d _ h]
  exact ⟨fun ⟨_,a,b⟩ => Nat.lt_of_le_of_lt a b,fun u => ⟨r,Nat.le_refl _,u⟩⟩

end Talmud.GrainThreshold
