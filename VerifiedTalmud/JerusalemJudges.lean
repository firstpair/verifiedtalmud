import VerifiedTalmud.Catalog
/-! 105a:2. Compare the three judges and the two-person selection in the Mishnah. The terminology question is independent. -/
namespace Talmud.JerusalemJudges
open Catalog

def three : List Person := [«admon»,«chanan-the-egyptian»,«chanan-ben-avshalom»]
def two : List Person := [«admon»,«chanan-ben-avshalom»]

theorem omission (p : Person) : p ∈ three ∧ p ∉ two ↔ p = «chanan-the-egyptian» := by
  have h : «chanan-the-egyptian» ≠ «chanan-ben-avshalom» := by decide
  have i : «chanan-the-egyptian» ≠ «admon» := by decide
  simp [three,two]
  grind

theorem preserveOrder : three.erase «chanan-the-egyptian» = [«admon»,«chanan-ben-avshalom»] := by decide

end Talmud.JerusalemJudges
