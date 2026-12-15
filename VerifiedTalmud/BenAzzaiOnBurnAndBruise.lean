import VerifiedTalmud.Catalog
/-! 84b:18–19. Ben Azzai holds that “burn” alone means a burn without a bruise; the Torah wrote “bruise” to show that a burn with a bruise counts, and without it does not. The flags mark a burn and a bruise. Alternatively, everyone agrees that “burn” covers a burn with or without a bruise. The flags mark this broad reading and a bruise. -/
namespace Talmud.BenAzzaiOnBurnAndBruise
open Catalog

def paragraph18 : List String := ["בן", "עזאי", "אומר", "חבורה", "נאמרה", "תחילה", "סבר", "כויה", "דלית", "בה", "חבורה", "משמע", "כתב", "רחמנא", "חבורה", "לגלויי", "עלה", "דכויה", "דאית", "בה", "חבורה", "אין", "אי", "לא", "לא", "ואמסקנא", "קיימי"]
def paragraph19 : List String := ["אי", "נמי", "דכולי", "עלמא", "כויה", "בין", "דאית", "בה", "חבורה", "בין", "דלית", "בה", "חבורה", "משמע", "והכא"]

def words : List String := paragraph18 ++ paragraph19
abbrev liable (keviyya hasBruise : Bool) : Bool := keviyya && hasBruise
abbrev covered (broadReading hasBruise : Bool) : Bool := broadReading || hasBruise

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 0).take 2 = ["בן", "עזאי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 6 = ["בן", "עזאי", "אומר", "חבורה", "נאמרה", "תחילה"]) ∧
    (liable true true = true ∧ liable true false = false ∧ liable false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 32).take 9 = ["בין", "דאית", "בה", "חבורה", "בין", "דלית", "בה", "חבורה", "משמע"]) ∧
    (covered true false = true ∧ covered false false = false ∧ covered r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BenAzzaiOnBurnAndBruise
