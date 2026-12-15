import VerifiedTalmud.Catalog
/-! 5a:11. Compare ordinary visibility with the proposed allowance for unusually good eyesight. Apply the conclusion to an event invisible to an ordinary witness. -/
namespace Talmud.ExceptionalEyesightInTestimony
open Catalog

def words : List String := ["פשיטא", "מהו", "דתימא", "ליחוש", "לנהורא", "בריא", "קמשמע", "לן"]

abbrev plausibleSight (allowExceptional ordinary exceptional : Bool) := ordinary || (allowExceptional && exceptional)

theorem textualCase (o e : Bool) :
    ((words.drop 1).take 5 = ["מהו", "דתימא", "ליחוש", "לנהורא", "בריא"]) ∧
    (plausibleSight true o e ≠ plausibleSight false o e ↔ o = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 3).take 5 = ["ליחוש", "לנהורא", "בריא", "קמשמע", "לן"]) ∧
    (plausibleSight false false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExceptionalEyesightInTestimony
