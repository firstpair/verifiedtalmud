import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 80b:4. The Gemara ranks Rabbi Yehuda between Rabbi Neḥemya and the Rabbis while discussing Rav’s proposal.
MODEL: Use integral common units to test the provisional ranking independently of the later objection to the identifications.
-/
namespace Talmud.LimeRanking
open Catalog

def test (v : Person) (n y sages : Nat) := n<y ∧ y<sages ∧ (v=«rabbi-yehudah-b-ilai» ∨ v=«rabbi-nehemiyah»)

theorem room (n s : Nat) :
    (∃ y, test «rabbi-yehudah-b-ilai» n y s) ↔ n+2≤s := by
  constructor
  · rintro ⟨y,h⟩; unfold test at h; omega
  · intro h; exact ⟨n+1,by omega,by omega,Or.inl rfl⟩

theorem unique (n s a b : Nat) (x : test «rabbi-yehudah-b-ilai» n a s) (y : test «rabbi-nehemiyah» n b s) (h : s=n+2) :
    a=b ∧ a=n+1 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-nehemiyah»] at * <;> omega

end Talmud.LimeRanking
