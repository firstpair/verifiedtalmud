import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:12:4. Rabbi Yehuda treats the tunnels as profane. The later argument tests sanctity by the obligation to leave by a short route.
MODEL: Represent consistency with the reported classification by a profane tunnel, or test its alternative under the shortest-route requirement. The ritual cleanliness argument is separate.
-/
namespace Talmud.TunnelShortestRoute
open Catalog

def test (v : Person) (alternative : Prop) (best used : Nat) := v=«rabbi-yehudah-b-ilai» ∧ best≤used ∧ (alternative → used≤best)

theorem criterion (b u : Nat) :
    test «rabbi-yehudah-b-ilai» False b u ∧ ¬test «rabbi-yehudah-b-ilai» True b u ↔ b<u := by
  simp [test] at * <;> grind

theorem boundary (b u k : Nat) (h : test «rabbi-yehudah-b-ilai» False b u) (q : k≤u) :
    test «rabbi-yehudah-b-ilai» True b (u-k) ↔ k=u-b := by
  simp [test] at * <;> grind

end Talmud.TunnelShortestRoute
