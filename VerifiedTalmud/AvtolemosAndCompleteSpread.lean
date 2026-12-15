import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49b:16–18. Fix the verbal analogy and track whether the argument establishes purity. Failure of this argument leaves status open. For complete whitening, model the head-to-foot comparison followed by the verbal analogy to garments. -/
namespace Talmud.AvtolemosAndCompleteSpread
open Catalog

def paragraph16 : List String := ["תא", "שמע", "רבי", "נתן", "בן", "אבטולמוס", "אומר", "מנין", "לפריחה", "בבגדים", "שהיא", "טהורה", "נאמר", "קרחת", "וגבחת", "בבגדים", "ונאמר", "קרחת", "וגבחת", "באדם"]
def paragraph17 : List String := ["מה", "להלן", "פרח", "בכולו", "טהור", "אף", "כאן", "פרח", "בכולו", "טהור"]
def paragraph18 : List String := ["והתם", "מנא", "לן", "דכתיב", "(ויקרא", "יג,", "יב)", "מראשו", "ועד", "רגליו", "ואיתקש", "ראשו", "לרגל", "מה", "להלן", "כולו", "הפך", "לבן", "פרח", "בכולו", "טהור", "אף", "כאן", "כולו", "הפך", "לבן", "פרח", "בכולו", "טהור"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev teacher := «rabbi-natan-ben-avtolemos»
abbrev headCase (white analogy : Bool) := white && analogy
abbrev garmentCase (white analogy verbal : Bool) := headCase white analogy && verbal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-ben-avtolemos» then decide ((words.drop 2).take 4 = ["רבי", "נתן", "בן", "אבטולמוס"]) else
  false

theorem textualCase (w a : Bool) :
    (inPassage «rabbi-natan-ben-avtolemos» = true ∧
     (words.drop 2).take 10 = ["רבי", "נתן", "בן", "אבטולמוס", "אומר", "מנין", "לפריחה", "בבגדים", "שהיא", "טהורה"] ∧
     (words.drop 20).take 10 = ["מה", "להלן", "פרח", "בכולו", "טהור", "אף", "כאן", "פרח", "בכולו", "טהור"]) ∧
    (teacher = «rabbi-natan-ben-avtolemos» ∧ garmentCase w a true = headCase w a) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

theorem consequence (a v : Bool) :
    (inPassage «rabbi-natan-ben-avtolemos» = true ∧
     (words.drop 12).take 8 = ["נאמר", "קרחת", "וגבחת", "בבגדים", "ונאמר", "קרחת", "וגבחת", "באדם"] ∧
     (words.drop 40).take 3 = ["ואיתקש", "ראשו", "לרגל"]) ∧
    (garmentCase true a v = true ↔ a = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

end Talmud.AvtolemosAndCompleteSpread
