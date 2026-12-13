import VerifiedTalmud.Catalog
/-! Shabbat 56a:14–16, 56b:1–4. DISPUTE: Rav and Shmuel differ
about the interpretation of David's conduct. MODEL: represent Rav's
counterfactual as a one-way constraint on candidate scenarios. No
causal sufficiency or historical verdict follows. -/
namespace Talmud.DavidReports
open Catalog

def account (authority king servant heir : Person) (accepted : Bool) :=
  king = «king-david» ∧ servant = «tsiva» ∧ heir = «mefiboshet» ∧
    ((authority = «rav» ∧ accepted = true) ∨ (authority = «shmuel-(amora)» ∧ accepted = false))

theorem rivals (a : Bool) :
    account «rav» «king-david» «tsiva» «mefiboshet» a ↔ ¬ account «shmuel-(amora)» «king-david» «tsiva» «mefiboshet» a := by
  cases a <;> simp +decide [account]

def scenario (via speaker king one two : Person) (a division worship exile : Bool) :=
  via = «rav-yehudah-b-yechezkel» ∧ speaker = «rav» ∧ king = «king-david» ∧ one = «rehoboam» ∧ two = «yerovam-(son-of-nebat)» ∧
  (a = false → division = false ∧ worship = false ∧ exile = false)

theorem necessary (a d w e : Bool)
    (h : scenario «rav-yehudah-b-yechezkel» «rav» «king-david» «rehoboam» «yerovam-(son-of-nebat)» a d w e)
    (event : d=true ∨ w=true ∨ e=true) : account «rav» «king-david» «tsiva» «mefiboshet» a := by
  cases a <;> simp +decide [scenario,account] at *
  grind

theorem insufficient (d w e : Bool) :
    scenario «rav-yehudah-b-yechezkel» «rav» «king-david» «rehoboam» «yerovam-(son-of-nebat)» true d w e := by
  simp [scenario]

theorem splicing (a d w e : Bool) (h : account «shmuel-(amora)» «king-david» «tsiva» «mefiboshet» a) :
    scenario «rav-yehudah-b-yechezkel» «rav» «king-david» «rehoboam» «yerovam-(son-of-nebat)» a d w e ↔ d=false ∧ w=false ∧ e=false := by
  simp +decide [account] at h
  simp [scenario,h]

theorem independent (d w : Bool) :
    (∃ a, scenario «rav-yehudah-b-yechezkel» «rav» «king-david» «rehoboam» «yerovam-(son-of-nebat)» a d w false) ∧
    (∃ a, scenario «rav-yehudah-b-yechezkel» «rav» «king-david» «rehoboam» «yerovam-(son-of-nebat)» a d w true) :=
  ⟨⟨true,insufficient ..⟩,⟨true,insufficient ..⟩⟩

end Talmud.DavidReports
