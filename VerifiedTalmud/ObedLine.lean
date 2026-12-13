import VerifiedTalmud.Catalog

namespace Talmud.ObedLine
open Catalog

/- SOURCE: Bava Kamma 38b:7.
MODELING: Relative indices on the five-person sequence explicitly listed. One unit is one generation in that exposition. No absolute chronology, genetic inference or general law relating days to generations. -/

def sequence (g : Person → Nat) (a b c d e : Person) :=
  g b = g a + 1 ∧ g c = g b + 1 ∧ g d = g c + 1 ∧ g e = g d + 1

def report (via who : Person) (g : Person → Nat) :=
  via = «rabbi-chiyya-b-abba» ∧ who = «rabbi-yehoshua-b-korha» ∧
  sequence g «obed» «jesse» «king-david» «king-solomon» «rehoboam»

theorem four (g : Person → Nat)
    (h : sequence g «obed» «jesse» «king-david» «king-solomon» «rehoboam») :
    g «rehoboam» - g «obed» = 4 ∧ g «king-solomon» - g «obed» = 3 := by
  unfold sequence at h
  omega

theorem midpoint {g} (h : report «rabbi-chiyya-b-abba» «rabbi-yehoshua-b-korha» g) :
    2 * g «king-david» = g «obed» + g «rehoboam» := by
  unfold report sequence at h
  omega

theorem translate {g} (h : report «rabbi-chiyya-b-abba» «rabbi-yehoshua-b-korha» g)
    (n : Nat) :
    report «rabbi-chiyya-b-abba» «rabbi-yehoshua-b-korha» (fun p => g p + n) := by
  unfold report sequence at *
  exact ⟨rfl,rfl,by simp only; omega⟩

theorem consistent :
    ∃ g, report «rabbi-chiyya-b-abba» «rabbi-yehoshua-b-korha» g ∧ g «obed» = 0 := by
  let g := fun p : Person => if p = «obed» then 0 else if p = «jesse» then 1 else
    if p = «king-david» then 2 else if p = «king-solomon» then 3 else 4
  exact ⟨g,⟨rfl,rfl,by unfold sequence; unfold g; decide⟩,by unfold g; decide⟩

end Talmud.ObedLine
