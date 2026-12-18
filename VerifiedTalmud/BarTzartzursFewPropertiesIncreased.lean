import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 91a:20–21. The first flag marks a surplus at death, the second property that increased later. The properties of the house of bar Tzartzur were few and then increased. Rav Amram told them to appease the claimants. Just as properties that were many and decreased keep their status, those that increased count: each takes his mother’s ketubba. -/
namespace Talmud.BarTzartzursFewPropertiesIncreased
open Catalog

def paragraph20 : List String := ["ת\"ש", "דניכסי", "דבי", "בר", "צרצור", "מועטין", "ונתרבו", "הוו", "ואתו", "לקמיה", "דרב", "עמרם", "אמר", "להו", "זילו", "פייסינהו", "לא", "אשגחו"]
def paragraph21 : List String := ["אמר", "להו", "אי", "לא", "מפייסיתו", "להו", "מחינא", "לכו", "בסילוא", "דלא", "מבע", "דמא", "שדרינהו", "לקמיה", "דרב", "נחמן", "אמר", "להן", "כשם", "שמרובין", "ונתמעטו"]

def words : List String := paragraph20 ++ paragraph21
abbrev separateKetubbot (surplusAtDeath increasedLater : Bool) : Bool := surplusAtDeath || increasedLater

def inPassage (p : Person) : Bool :=
  if p = «bar-tzartzur» then decide ((words.drop 3).take 2 = ["בר", "צרצור"]) else
  if p = «rav-amram» then decide ((words.drop 10).take 2 = ["דרב", "עמרם"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 32).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «bar-tzartzur» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 7 = ["דניכסי", "דבי", "בר", "צרצור", "מועטין", "ונתרבו", "הוו"]) ∧
    (separateKetubbot false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    (inPassage «bar-tzartzur» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 36).take 3 = ["כשם", "שמרובין", "ונתמעטו"]) ∧
    (separateKetubbot s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BarTzartzursFewPropertiesIncreased
