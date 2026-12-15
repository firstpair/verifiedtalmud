import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 79b:4–6. For Hananya absence of concern removes this reason to reserve the offspring. Identical residual assumptions leave the two cases alike. The response preserves concern about death but distinguishes the case retaining value in the hide. -/
namespace Talmud.TheSurvivingHideAndTheRiskToPrincipal
open Catalog

def paragraph4 : List String := ["בשלמא", "לחנניה", "היינו", "דלא", "חיישינן", "למיתה"]
def paragraph5 : List String := ["אלא", "רבנן", "אי", "חיישי", "למיתה", "אפי'", "ולד", "בהמת", "מלוג", "נמי", "לא", "ואי", "לא", "חיישי", "למיתה", "אפילו", "ולד", "שפחת", "מלוג", "נמי"]
def paragraph6 : List String := ["לעולם", "חיישי", "למיתה", "ושאני", "בהמה", "דאיכא", "עורה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev reserve59 (concern remnant : Bool) := concern && !remnant

def inPassage (p : Person) : Bool :=
  if p = «hananya-nephew-of-josiah» then decide ((words.drop 1).take 1 = ["לחנניה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «hananya-nephew-of-josiah» = true ∧
     (words.drop 0).take 6 = ["בשלמא", "לחנניה", "היינו", "דלא", "חיישינן", "למיתה"] ∧
     (words.drop 6).take 5 = ["אלא", "רבנן", "אי", "חיישי", "למיתה"]) ∧
    (reserve59 false r = reserve59 false false ∧ reserve59 false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «hananya-nephew-of-josiah» = true ∧
     (words.drop 26).take 7 = ["לעולם", "חיישי", "למיתה", "ושאני", "בהמה", "דאיכא", "עורה"]) ∧
    (reserve59 c false ≠ reserve59 c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheSurvivingHideAndTheRiskToPrincipal
