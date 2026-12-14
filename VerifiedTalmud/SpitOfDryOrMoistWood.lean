import VerifiedTalmud.Catalog
/-! 33a:4–5. The first flag selects the first version, in which the dispute concerns dry wood; in the second it concerns moist wood. A true flag marks dry wood. -/
namespace Talmud.SpitOfDryOrMoistWood
open Catalog

def paragraph4 : List String := ["חזרא", "רב", "נחמן", "אסר", "ורב", "ששת", "שרי", "ברטיבא", "כולי", "עלמא", "לא", "פליגי", "דאסור", "כי", "פליגי", "ביבשתא", "מאן", "דאסר", "אמר", "לך", "לא", "נתנו", "עצים", "אלא", "להסקה", "ומאן", "דשרי", "אמר", "לך", "מה", "לי", "לצלות", "בו", "מה", "לי", "לצלות", "בגחלתו"]
def paragraph5 : List String := ["איכא", "דאמרי", "ביבשתא", "כולי", "עלמא", "לא", "פליגי", "דשרי", "כי", "פליגי", "ברטיבתא", "מאן", "דאסר", "דלא", "חזי", "להסקה", "ומאן", "דשרי", "אמר", "לך", "הא", "חזי", "להיסק", "גדול", "והלכתא", "יבשתא", "שרי", "רטיבתא", "אסור"]

def words : List String := paragraph4 ++ paragraph5
abbrev disputed (firstVersion dry : Bool) := if firstVersion then dry else !dry
abbrev ruling (dry : Bool) := dry

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 5).take 1 = ["ששת"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 7).take 9 = ["ברטיבא", "כולי", "עלמא", "לא", "פליגי", "דאסור", "כי", "פליגי", "ביבשתא"]) ∧
    (disputed true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 61).take 5 = ["והלכתא", "יבשתא", "שרי", "רטיבתא", "אסור"]) ∧
    (ruling d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SpitOfDryOrMoistWood
