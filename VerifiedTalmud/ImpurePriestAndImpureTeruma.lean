import VerifiedTalmud.Catalog
/-! 113b:9–10. “And die thereby, if they profane it” excludes teruma already profaned; with impure teruma (second flag) there is no death penalty. The Rabbi Elazar he quotes is not identified. Here the Merciful One included it by “kid”; with the verse (second flag) it takes effect whatever the general rule. -/
namespace Talmud.ImpurePriestAndImpureTeruma
open Catalog

def paragraph9 : List String := ["וסבר", "שמואל", "איסור", "חל", "על", "איסור", "והאמר", "שמואל", "משום", "ר'", "אלעזר", "מנין", "לכהן", "טמא", "שאכל", "תרומה", "טמאה", "שאינו", "במיתה", "שנאמר", "(ויקרא", "כב,", "ט)", "ומתו", "בו", "כי", "יחללוהו", "פרט", "לזו", "שמחוללת", "ועומדת"]
def paragraph10 : List String := ["איבעית", "אימא", "בעלמא", "איסור", "חל", "על", "איסור", "ושאני", "התם", "דמיעט", "רחמנא", "ומתו", "בו", "איבעית", "אימא", "בעלמא", "קסבר", "שמואל", "אין", "איסור", "חל", "על", "איסור", "ושאני", "הכא", "דרבי", "רחמנא", "גדי"]

def words : List String := paragraph9 ++ paragraph10
abbrev deathPenalty (impurePriest impureTeruma : Bool) := impurePriest && !impureTeruma
abbrev takesEffect (generalRule verseIncludes : Bool) := generalRule || verseIncludes

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["וסבר", "שמואל", "איסור"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 4 = ["פרט", "לזו", "שמחוללת", "ועומדת"]) ∧
    (deathPenalty p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 54).take 5 = ["ושאני", "הכא", "דרבי", "רחמנא", "גדי"]) ∧
    (takesEffect g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ImpurePriestAndImpureTeruma
