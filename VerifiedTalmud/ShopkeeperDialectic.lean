import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 53b:7-8. Rabbi Meir argues from Rabbi Yehuda’s premise without accepting misuse upon expenditure in his own position.
MODEL: Let h select the householder analogy, m personal acceptance of misuse and d adoption of that premise for debate. Assign Meir the dialectical reading in the reply and Yehuda the money changer analogy.
-/
namespace Talmud.ShopkeeperDialectic
open Catalog

def test (v : Person) (h m d : Prop) := (m → d) ∧ ((v=«rabbi-meir» ∧ h ∧ ¬m ∧ d) ∨ (v=«rabbi-yehudah-b-ilai» ∧ ¬h ∧ m))

theorem criterion (h m d : Prop) (q : test «rabbi-meir» h m d ∨ test «rabbi-yehudah-b-ilai» h m d) :
    d ∧ (h ↔ ¬m) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (h m d : Prop) (q : test «rabbi-meir» h m d) :
    test «rabbi-yehudah-b-ilai» (¬h) (¬m) d ∧ ¬test «rabbi-yehudah-b-ilai» (¬h) m d := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ShopkeeperDialectic
