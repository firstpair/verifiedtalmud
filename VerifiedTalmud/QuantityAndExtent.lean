import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 96b:1-3. Rabbi Yehuda and Shmuel differ over the extent of the anatomical prohibition.
MODEL: Separate the count of material in scope from the common olive threshold test. Do not import special whole-item exceptions.
-/
namespace Talmud.QuantityAndExtent
open Catalog

def test (v : Person) (central outer : Nat) := if v=«rabbi-yehudah-b-ilai» then central+outer else 0+central

theorem contrast (a b t : Nat) :
    t≤test «rabbi-yehudah-b-ilai» a b ∧ test «shmuel-(amora)» a b<t ↔ a<t ∧ t-a≤b := by
  simp [test,«rabbi-yehudah-b-ilai»,«shmuel-(amora)»] at * <;> omega

theorem shifting (a b k : Nat) (h : k≤b) :
    test «rabbi-yehudah-b-ilai» (a+k) (b-k)=test «rabbi-yehudah-b-ilai» a b ∧ test «shmuel-(amora)» (a+k) (b-k)=test «shmuel-(amora)» a b+k := by
  simp [test,«rabbi-yehudah-b-ilai»,«shmuel-(amora)»] at * <;> omega

end Talmud.QuantityAndExtent
