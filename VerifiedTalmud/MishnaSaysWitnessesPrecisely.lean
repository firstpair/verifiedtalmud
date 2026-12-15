import VerifiedTalmud.Catalog
/-! 23b:4. The first flag marks the singular “his judge” in the first clause, the second the plural “his witnesses” in the latter clause. The mishna changes number between the clauses, so its wording is deliberate. The flag marks that the wording is precise; the number counts the witnesses. Since the mishna is precise, “his witnesses” means a pair of witnesses, not a single one. -/
namespace Talmud.MishnaSaysWitnessesPrecisely
open Catalog

def words : List String := ["הא", "מדקתני", "רישא", "דיינו", "וסיפא", "עדיו", "אלמא", "דוקא", "קתני"]

abbrev preciseWording (singularJudge pluralWitnesses : Bool) : Bool := singularJudge && pluralWitnesses
abbrev appliesTo (precise : Bool) (witnesses : Nat) : Bool := !precise || decide (witnesses = 2)

theorem textualCase (w : Bool) :
    ((words.drop 1).take 5 = ["מדקתני", "רישא", "דיינו", "וסיפא", "עדיו"]) ∧
    (preciseWording true true = true ∧ preciseWording false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    ((words.drop 6).take 3 = ["אלמא", "דוקא", "קתני"]) ∧
    (appliesTo p 2 = true ∧ appliesTo true 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MishnaSaysWitnessesPrecisely
