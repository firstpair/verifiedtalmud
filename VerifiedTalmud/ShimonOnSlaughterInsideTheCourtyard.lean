import VerifiedTalmud.Catalog
/-! 111b:8–9. The first flag marks Rabbi Shimon’s view, the second that the bird was slaughtered inside the courtyard. The first tanna exempts a bird slaughtered inside and offered outside but holds one liable when it was slaughtered outside; Rabbi Shimon answers that as inside, so outside there is no liability. Plain Rabbi Shimon of the mishna is taken to be Rabbi Shimon bar Yoḥai. The first flag marks Rabbi Shimon’s view, the second slaughter inside. He excludes one who slaughters inside and offers outside, so he does not make slaughter inside a source of liability. -/
namespace Talmud.ShimonOnSlaughterInsideTheCourtyard
open Catalog

def paragraph8 : List String := ["אלא", "אסיפא", "קאי", "השוחט", "עוף", "בפנים", "והעלה", "בחוץ", "פטור", "שחט", "בחוץ", "והעלה", "בחוץ", "חייב", "ואמר", "ליה", "ר\"ש", "כי", "היכי", "דבפנים", "לא", "מיחייב", "בחוץ", "נמי", "לא", "מיחייב", "האי", "כל", "שאין", "חייבין", "מיבעי", "ליה"]
def paragraph9 : List String := ["אלא", "כי", "היכי", "דבחוץ", "מיחייב", "בפנים", "נמי", "מיחייב", "הא", "קתני", "חוץ", "מן", "השוחט", "בפנים", "והמעלה", "בחוץ"]

def words : List String := paragraph8 ++ paragraph9
abbrev liable (shimon slaughteredInside : Bool) : Bool := !shimon && !slaughteredInside

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 3 = ["ואמר", "ליה", "ר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 6 = ["השוחט", "עוף", "בפנים", "והעלה", "בחוץ", "פטור"]) ∧
    (liable s true = false ∧ liable false false = true ∧ liable true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 8 = ["הא", "קתני", "חוץ", "מן", "השוחט", "בפנים", "והמעלה", "בחוץ"]) ∧
    (liable true true = false ∧ liable true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ShimonOnSlaughterInsideTheCourtyard
