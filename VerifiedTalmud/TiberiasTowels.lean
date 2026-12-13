import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:3:7. Rabbi Hanina ben Akavia grants a separate permission for towels after bathing restrictions were relaxed.
MODEL: Use the Hananya ben Akavia spelling of the catalog for the sage of the three permissions. For an outing requiring both the cited baths and bringing towels, distinguish the separate permissions from the decision to bring them.
-/
namespace Talmud.TiberiasTowels
open Catalog

def test (v : Person) (b t c : Prop) := v=«rabbi-hananyah-b-akabia» ∧ (b ∧ (c → t))

theorem criterion (b c : Prop) :
    test «rabbi-hananyah-b-akabia» b True c ∧ ¬test «rabbi-hananyah-b-akabia» b False c ↔ b ∧ c := by
  simp [test] at * <;> grind

theorem boundary (b t : Prop) :
    test «rabbi-hananyah-b-akabia» b t False ∧ ¬test «rabbi-hananyah-b-akabia» b t True ↔ b ∧ ¬t := by
  simp [test] at * <;> grind

end Talmud.TiberiasTowels
