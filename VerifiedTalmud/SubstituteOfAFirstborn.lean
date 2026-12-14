import VerifiedTalmud.Catalog
/-! 5b:8–9. The first flag marks a firstborn, the second a substitute; the verse “it is the Lord’s” means the firstborn is sacrificed but its substitute is not. The first flag marks that the blood of a firstborn or tithe was mixed with that of other offerings, the second that those offerings go on the altar; then the mixed blood is offered. -/
namespace Talmud.SubstituteOfAFirstborn
open Catalog

def paragraph8 : List String := ["ולאביי", "האי", "סברא", "מנא", "ליה", "(ויקרא", "כז,", "כו)", "אם", "שור", "אם", "שה", "לה'", "הוא", "לה'", "קריב", "ואין", "תמורתו", "קריבה"]
def paragraph9 : List String := ["ורבא", "אין", "הכי", "נמי", "דמההוא", "קרא", "אלא", "הם", "למה", "לי", "לימד", "על", "בכור", "ומעשר", "שנתערב", "דמן", "בכל", "העולין", "שקריבין", "לגבי", "מזבח"]

def words : List String := paragraph8 ++ paragraph9
abbrev sacrificed (isFirstborn isSubstitute : Bool) := isFirstborn && !isSubstitute
abbrev bloodOffered (mixedWithOthers offeredOnAltar : Bool) := mixedWithOthers && offeredOnAltar

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["ולאביי", "האי"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["ורבא", "אין"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 4 = ["קריב", "ואין", "תמורתו", "קריבה"]) ∧
    (sacrificed true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 8 = ["לימד", "על", "בכור", "ומעשר", "שנתערב", "דמן", "בכל", "העולין"]) ∧
    (bloodOffered true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SubstituteOfAFirstborn
