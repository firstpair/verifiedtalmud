import VerifiedTalmud.Catalog
/-! 31a:10–12. The argument points to seeking release in one case and the prior opportunity before selection of the tithe in the other. These are explanations of reduced incentive. Food can still be used by its owner during impurity. The baraita at 31a:7 withholds permission to inspect one’s own firstborn, the sole case here without a stated alternative. -/
namespace Talmud.InterestsInThreeSelfRulings
open Catalog

def paragraph10 : List String := ["ורואה", "את", "קדשיו", "דאי", "בעי", "מיתשיל", "עלייהו"]
def paragraph11 : List String := ["ומעשרותיו", "דאי", "בעי", "שדי", "ביה", "מומא", "בכוליה", "עדריה"]
def paragraph12 : List String := ["ונשאל", "על", "טהרותיו", "דהא", "חזא", "ליה", "בימי", "טומאתו:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
def context31ap7 : List String := ["תנו", "רבנן", "כל", "הבכורות", "אדם", "רואה", "חוץ", "משל", "עצמו", "ורואה", "את", "קדשיו", "ואת", "מעשרותיו", "ונשאל", "על", "טהרותיו"]
inductive Property where
  | firstborn | consecrated | tithe | food
  deriving DecidableEq
inductive Alternative where
  | release | earlierBlemish | ownUse
  deriving DecidableEq
def alternative : Property → Option Alternative
  | .firstborn => none
  | .consecrated => some .release
  | .tithe => some .earlierBlemish
  | .food => some .ownUse

theorem textualCase  :
    ((words.drop 3).take 4 = ["דאי", "בעי", "מיתשיל", "עלייהו"] ∧
     (words.drop 8).take 7 = ["דאי", "בעי", "שדי", "ביה", "מומא", "בכוליה", "עדריה"]) ∧
    ((context31ap7.drop 2).take 7 = ["כל", "הבכורות", "אדם", "רואה", "חוץ", "משל", "עצמו"] ∧ (alternative .consecrated = some .release ∧ alternative .tithe = some .earlierBlemish)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Property) :
    ((words.drop 18).take 5 = ["דהא", "חזא", "ליה", "בימי", "טומאתו:"]) ∧
    ((context31ap7.drop 2).take 7 = ["כל", "הבכורות", "אדם", "רואה", "חוץ", "משל", "עצמו"] ∧ (alternative .food = some .ownUse ∧ (alternative x = none ↔ x = .firstborn))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.InterestsInThreeSelfRulings
