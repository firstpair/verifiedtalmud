import VerifiedTalmud.Catalog
/-! 136a:15. Use distinct event times. The son sells before his own death and dies before the father. The dispute continues on 136b. With the other premises fixed, Rabbi Yohanan requires survival past the father because use counts as title. Reish Lakish does not. -/
namespace Talmud.TheSonDiesBeforeTheFather
open Catalog

def words : List String := ["הכותב", "נכסיו", "לבנו", "לאחר", "מותו:", "איתמר", "מכר", "הבן", "בחיי", "האב", "ומת", "הבן", "בחיי", "האב"]

abbrev order490 (sale son father : Nat) := sale < son ∧ son < father
abbrev purchase490 (useAsTitle : Bool) (son father : Nat) := useAsTitle = false ∨ father < son

theorem textualCase (s b f : Nat) :
    ((words.drop 6).take 4 = ["מכר", "הבן", "בחיי", "האב"]) ∧
    (order490 s b f → s < f ∧ ¬ f < b) := by
  refine ⟨by decide, ?_⟩
  unfold order490
  omega

theorem consequence (s b f : Nat) :
    ((words.drop 10).take 4 = ["ומת", "הבן", "בחיי", "האב"]) ∧
    (order490 s b f → ¬ purchase490 true b f ∧ purchase490 false b f) := by
  refine ⟨by decide, ?_⟩
  simp [order490, purchase490]; omega

end Talmud.TheSonDiesBeforeTheFather
