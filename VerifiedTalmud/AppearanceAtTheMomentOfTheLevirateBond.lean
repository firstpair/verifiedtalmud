import VerifiedTalmud.Catalog
/-! 107b:3. Compare retaining the original apparent relationship with testing only the position after refusal. The former preserves the father’s restriction when the apparent daughter-in-law refuses later. Once she appeared to be the rival of his daughter, the same restriction survives any later refusal. If the appearance never arose, this particular argument supplies no restriction. -/
namespace Talmud.AppearanceAtTheMomentOfTheLevirateBond
open Catalog

def words : List String := ["אלמא", "בשעת", "נפילה", "נראית", "ככלתו", "הכא", "נמי", "בשעת", "נפילה", "נראית", "כצרת", "בתו"]

abbrev guarded953 (atBond laterRefusal : Bool) := atBond || (atBond && !laterRefusal)
abbrev current953 (atBond laterRefusal : Bool) := atBond && !laterRefusal

theorem textualCase (a r : Bool) :
    ((words.drop 1).take 4 = ["בשעת", "נפילה", "נראית", "ככלתו"]) ∧
    (guarded953 a r = true ∧ current953 a r = false ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (a r : Bool) :
    ((words.drop 5).take 7 = ["הכא", "נמי", "בשעת", "נפילה", "נראית", "כצרת", "בתו"]) ∧
    (guarded953 a r = a ∧ guarded953 true r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.AppearanceAtTheMomentOfTheLevirateBond
