import VerifiedTalmud.Catalog
/-! 74a:6–7. The first flag marks an item sold by count, the second a homeowner’s loaf, the third Rabbi Akiva’s view. Items sold by count are not nullified; that list was taught in tractate Orla, where the item fit for orla is orla and the item fit for diverse kinds is diverse kinds. The flags are as above. Only Rabbi Akiva adds a homeowner’s loaves to the items that are not nullified, and that too was taught in Orla. ר״ע is Rabbi Akiva. -/
namespace Talmud.HomeownersLoavesAreNotNullified
open Catalog

def paragraph6 : List String := ["הא", "תנא", "ליה", "התם", "הראוי", "לערלה", "ערלה", "הראוי", "לכלאי", "הכרם", "כלאי", "הכרם"]
def paragraph7 : List String := ["וליתני", "ככרות", "של", "בעה\"ב", "לענין", "חמץ", "בפסח", "מאן", "שמעת", "דא\"ל", "ר\"ע", "הא", "תנא", "ליה", "התם", "ר\"ע", "מוסיף", "אף", "ככרות", "של", "בעה\"ב:"]

def words : List String := paragraph6 ++ paragraph7
abbrev notNullified (countedItem homeownerLoaf akiva : Bool) : Bool := countedItem || (homeownerLoaf && akiva)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 27).take 2 = ["ר\"ע", "מוסיף"]) else
  false

theorem textualCase (l a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 8 = ["הראוי", "לערלה", "ערלה", "הראוי", "לכלאי", "הכרם", "כלאי", "הכרם"]) ∧
    (notNullified true l a = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 28).take 4 = ["מוסיף", "אף", "ככרות", "של"]) ∧
    (notNullified false true true = true ∧ notNullified false true false = false ∧ notNullified false false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HomeownersLoavesAreNotNullified
