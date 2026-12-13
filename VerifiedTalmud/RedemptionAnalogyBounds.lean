import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 14a:6-7. Rabbi Eliezer’s maintenance-fund rule appears supported by a restriction before redemption. The reply limits the premise to altar-related confusion.
MODEL: Compare the rival explanations of this preliminary inference, not redemption law generally.
-/
namespace Talmud.RedemptionAnalogyBounds
open Catalog

def test (v : Person) (maintenance redeemed : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ maintenance ∧ ¬redeemed

theorem contrast (m r : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» m r ∧ ¬(¬m ∧ ¬r)) ↔ m ∧ ¬r := by
  simp [test] at * <;> grind

theorem blind (r : Prop) :
    ¬(test «rabbi-eliezer-b-hyrcanus» True r ↔ test «rabbi-eliezer-b-hyrcanus» False r) ↔ ¬r := by
  simp [test] at * <;> grind

end Talmud.RedemptionAnalogyBounds
