import VerifiedTalmud.Catalog
/-! 32a:12–13. The first flag marks a stable, the second that the animal stands within the city limits. Only then is he exempt; in a public place he is always obliged. The first flag marks a stable, the second that the animal stands beyond the limits. In a public place he is obliged only beyond the limits; in a stable never. -/
namespace Talmud.WithinTheCityLimits
open Catalog

def paragraph12 : List String := ["מצאה", "ברפת", "אינו", "חייב:", "א\"ר", "יצחק", "והוא", "שעומדת", "תוך", "לתחום", "מכלל", "דברשות", "הרבים", "ואפילו", "בתוך", "התחום", "נמי", "חייב"]
def paragraph13 : List String := ["איכא", "דמתני", "לה", "אסיפא", "ברה\"ר", "חייב", "בה", "אמר", "רבי", "יצחק", "והוא", "שעומדת", "חוץ", "לתחום", "מכלל", "דברפת", "אפילו", "עומדת", "חוץ", "לתחום", "נמי", "אינו", "חייב", "בה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev obligedFirst (inStable withinLimits : Bool) : Bool := !inStable || !withinLimits
abbrev obligedSecond (inStable beyondLimits : Bool) : Bool := !inStable && beyondLimits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 25).take 4 = ["אמר", "רבי", "יצחק", "והוא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 6).take 4 = ["והוא", "שעומדת", "תוך", "לתחום"]) ∧
    (obligedFirst true true = false ∧ obligedFirst true false = true ∧ obligedFirst false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 28).take 4 = ["והוא", "שעומדת", "חוץ", "לתחום"]) ∧
    (obligedSecond true b = false ∧ obligedSecond false true = true ∧ obligedSecond false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WithinTheCityLimits
