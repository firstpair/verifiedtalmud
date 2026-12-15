import VerifiedTalmud.Catalog
/-! 8b:1–2. Record tithe and the Sabbatical Year in order. Test application by the individual-conquest rationale alone. The proposed enclosure prevents contact with the soil. Other possible sources of impurity are outside the model. -/
namespace Talmud.LandObligationsAndProtectedEntryIntoSyria
open Catalog

def paragraph1 : List String := ["כקונה", "בפרוארי", "ירושלים", "חייבת", "במעשר", "ובשביעית", "כא\"י", "קסבר", "כיבוש", "יחיד", "שמיה", "כיבוש"]
def paragraph2 : List String := ["והרוצה", "ליכנס", "לה", "בטהרה", "נכנס", "והאמרת", "עפרה", "טמא", "בשידה", "תיבה", "ומגדל"]

def words : List String := paragraph1 ++ paragraph2
abbrev obligations (counts : Bool) := (counts,counts)
abbrev soilExposure (impure protectedEntry : Bool) := impure && !protectedEntry

theorem textualCase (c : Bool) :
    ((words.drop 3).take 4 = ["חייבת", "במעשר", "ובשביעית", "כא\"י"] ∧
     (words.drop 7).take 5 = ["קסבר", "כיבוש", "יחיד", "שמיה", "כיבוש"]) ∧
    (obligations c = (true,true) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    ((words.drop 12).take 5 = ["והרוצה", "ליכנס", "לה", "בטהרה", "נכנס"] ∧
     (words.drop 18).take 5 = ["עפרה", "טמא", "בשידה", "תיבה", "ומגדל"]) ∧
    (soilExposure true p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LandObligationsAndProtectedEntryIntoSyria
