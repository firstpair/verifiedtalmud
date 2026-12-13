import VerifiedTalmud.Catalog
/-! 4b:11. TEXT Use the parenthetical transmission as printed in this witness. Rabbi Musya reports a teaching of Rabbi Musya the Great. The rule concerns relaying a message, not its initial delivery. -/
namespace Talmud.PermissionToRelay
open Catalog

def attribution : List String := ["אמר", "ר'", "(מוסיא", "בר", "בריה", "דרבי", "מסיא", "משמיה", "דר'", "מוסיא)", "רבה"]

def assigned (p : Person) (i : Nat) :=
  attribution[i]? = some "(מוסיא" ∧ p = «rabbi-musya-grandson-of-rabbi-masya» ∨
  attribution[i]? = some "מוסיא)" ∧ p = «rabbi-musya-the-great»

theorem locations : assigned «rabbi-musya-grandson-of-rabbi-masya» 2 ∧ assigned «rabbi-musya-the-great» 9 ∧ attribution[7]? = some "משמיה" := by
  unfold assigned
  decide

def allowed (reporter author : Person) (grant : Option Nat) (whenSent : Nat) :=
  reporter = «rabbi-musya-grandson-of-rabbi-masya» ∧ author = «rabbi-musya-the-great» ∧ ∃ t, grant = some t ∧ t ≤ whenSent

theorem earlier (g : Option Nat) (t : Nat) (h : allowed «rabbi-musya-grandson-of-rabbi-masya» «rabbi-musya-the-great» g t) :
    ∃ a, g = some a ∧ ∀ n, allowed «rabbi-musya-grandson-of-rabbi-masya» «rabbi-musya-the-great» g n ↔ a ≤ n := by
  obtain ⟨_,_,a,rfl,_⟩ := h
  exact ⟨a,rfl,by simp [allowed]⟩

theorem noGrant (n : Nat) : ¬allowed «rabbi-musya-grandson-of-rabbi-masya» «rabbi-musya-the-great» none n := by
  simp [allowed]

end Talmud.PermissionToRelay
