import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4a:4–6. The first flag says the nazirite delayed his shaving, the second that he delayed his offerings. Rav Aḥa son of Rav Ika counts the late shaving; the next paragraph adds that this holds even for the view that shaving is not indispensable. He counts the late offerings, so either delay is a transgression and only timely shaving and offerings avoid it. -/
namespace Talmud.DelayedShavingAndDelayedOfferings
open Catalog

def paragraph4 : List String := ["רב", "אחא", "בריה", "דרב", "איקא", "אמר", "עובר", "בבל", "תאחר", "תגלחתו"]
def paragraph5 : List String := ["ולא", "מיבעיא", "למ''ד", "תגלחת", "מעכבת", "אלא", "אפי'", "למ''ד", "תגלחת", "אינה", "מעכבת", "מצות", "גילוח", "מיהא", "לא", "מיקיים"]
def paragraph6 : List String := ["מר", "זוטרא", "בריה", "דרב", "מרי", "אמר", "עובר", "בבל", "תאחר", "קרבנותיו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev transgressesDelay (shavingLate offeringsLate : Bool) : Bool := shavingLate || offeringsLate

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 0).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 26).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 6).take 4 = ["עובר", "בבל", "תאחר", "תגלחתו"]) ∧
    (transgressesDelay true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 32).take 4 = ["עובר", "בבל", "תאחר", "קרבנותיו"]) ∧
    (transgressesDelay s true = true ∧ transgressesDelay false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DelayedShavingAndDelayedOfferings
