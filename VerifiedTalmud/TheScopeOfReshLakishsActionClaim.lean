import VerifiedTalmud.Catalog
/-! 65a:15. The aligned answer supplies the disputed act. Read the abbreviations as Resh Lakish and Akiva. Only Akiva’s standard counts it here. Test any single verdict against the two positions. The qualification is essential. -/
namespace Talmud.TheScopeOfReshLakishsActionClaim
open Catalog

def words : List String := ["כי", "קאמר", "ר\"ל", "נמי", "לר\"ע", "אבל", "לרבנן", "לא"]

abbrev significant (akiva : Bool) := akiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 1 = ["ר\"ל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["לר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 8 = ["כי", "קאמר", "ר\"ל", "נמי", "לר\"ע", "אבל", "לרבנן", "לא"]) ∧
    (significant true = true ∧ significant false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 4 = ["לר\"ע", "אבל", "לרבנן", "לא"]) ∧
    (v ≠ significant true ∨ v ≠ significant false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheScopeOfReshLakishsActionClaim
