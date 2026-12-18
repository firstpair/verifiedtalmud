import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6b:7–8. They could not be locked and Mar Shmuel passed through them without comment; the second flag marks that they could not be locked. Those gateways were sealed, so they prove nothing about doors that are left open; the second flag marks the sealing. -/
namespace Talmud.GatewaysOfNehardeaHalfBuried
open Catalog

def paragraph7 : List String := ["בעו", "מיניה", "מרב", "ענן", "צריך", "לנעול", "או", "אין", "צריך", "לנעול", "אמר", "להו", "תא", "חזי", "הני", "אבולי", "דנהרדעא", "דטימן", "עד", "פלגייהו", "בעפרא", "ועייל", "ונפיק", "מר", "שמואל", "ולא", "אמר", "להו", "ולא", "מידי"]
def paragraph8 : List String := ["אמר", "רב", "כהנא", "הנך", "מגופות", "הואי"]

def words : List String := paragraph7 ++ paragraph8
abbrev inferNoLock (shmuelSilent unlockable : Bool) := shmuelSilent && unlockable
abbrev proofHolds (silent sealedAnyway : Bool) := silent && !sealedAnyway

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 2).take 2 = ["מרב", "ענן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 3 = ["ונפיק", "מר", "שמואל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph8.drop 1).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (u : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 4 = ["דטימן", "עד", "פלגייהו", "בעפרא"]) ∧
    (inferNoLock true u = u)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 3 = ["הנך", "מגופות", "הואי"]) ∧
    (proofHolds s true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GatewaysOfNehardeaHalfBuried
