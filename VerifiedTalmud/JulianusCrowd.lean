import VerifiedTalmud.Catalog
/-! Jerusalem Nedarim 3:2:1–2. Contrast a single sighting with a
cumulative count. Use two nonoverlapping groups as a countermodel to
inferring visibility from a total. No claim about actual troop movements. -/
namespace Talmud.JulianusCrowd
open Catalog

def multitude : List String := ["לוּלְיָינוּס", "מַלְכָּא", "כַּד", "נְחַת", "לְתַמָּן", "נְחוֹת", "עִימֵּיהּ", "מֵאָה", "עֶשְׂרִים", "רִיבְּוָון."]

def total (p : Person) (a b : Nat) := p = «emperor-julianus» ∧ a+b = 120*10000
def oneLook (a b n : Nat) := n ≤ a ∨ n ≤ b
theorem bound (a b : Nat) (h : total «emperor-julianus» a b) : oneLook a b 600000 := by
  unfold total at h
  unfold oneLook
  omega
theorem sharp (n : Nat) :
    (∀ a b, total «emperor-julianus» a b → oneLook a b n) ↔ n ≤ 600000 := by
  constructor
  · intro h
    have := h 600000 600000 ⟨rfl,by decide⟩
    simpa [oneLook] using this
  · intro t a b h
    have := bound a b h
    unfold oneLook at *
    omega
theorem limits : ∃ a b, total «emperor-julianus» a b ∧ ¬oneLook a b (120*10000) := by
  exact ⟨600000,600000,⟨rfl,by decide⟩, by unfold oneLook; omega⟩
theorem full (a b : Nat) (h : total «emperor-julianus» a b) :
    oneLook a b (120*10000) ↔ a=0 ∨ b=0 := by
  unfold total at h
  unfold oneLook
  omega

end Talmud.JulianusCrowd
