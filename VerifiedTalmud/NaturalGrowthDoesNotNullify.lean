import VerifiedTalmud.Catalog
/-! 42b:1–2. The first flag marks a deliberate act of the gentile, the second that the part came off by natural growth. Shaving the idol is the gentile’s act, so the shavings lose their status. He says an idol’s status is not revoked by its natural manner of growth: leaves that fall by nature are not nullified, whatever else happens. -/
namespace Talmud.NaturalGrowthDoesNotNullify
open Catalog

def paragraph1 : List String := ["והא", "שיפויין", "דעיקר", "עבודת", "כוכבים", "קיימת", "וקתני", "לצרכה", "היא", "אסורה", "ושיפוייה", "מותרין"]
def paragraph2 : List String := ["רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "לפי", "שאין", "עבודת", "כוכבים", "בטלה", "דרך", "גדילתה"]

def words : List String := paragraph1 ++ paragraph2
abbrev nullified (gentileAct naturalGrowth : Bool) : Bool := gentileAct && !naturalGrowth

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 12).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 7).take 5 = ["לצרכה", "היא", "אסורה", "ושיפוייה", "מותרין"]) ∧
    (nullified true false = true ∧ nullified false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 19).take 6 = ["שאין", "עבודת", "כוכבים", "בטלה", "דרך", "גדילתה"]) ∧
    (nullified a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NaturalGrowthDoesNotNullify
