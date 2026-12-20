import VerifiedTalmud.Catalog
/-! 98b:6–7, 98b:8, 98b:9–10. Classify the three current impediments to allocation. The variant in parentheses concerning touching does not enter the test. Treat a temporary and a lasting blemish as two states. Both are exceptions to the general link between service and allocation. Assume that the only tests on an otherwise available hide are the meat entitlement and purity at the specified stages. Compare the two blood-stage possibilities while holding later purity fixed. -/
namespace Talmud.DistributionAtTheBloodService
open Catalog

def paragraph6 : List String := ["מתני׳", "טבול", "יום", "ומחוסר", "כיפורים", "אינן", "חולקין", "בקדשים", "לאכול", "לערב"]
def paragraph7 : List String := ["אונן", "(אינו)", "נוגע", "ואינו", "מקריב", "ואינו", "חולק", "לאכול", "לערב"]
def paragraph8 : List String := ["בעלי", "מומין", "בין", "בעלי", "מומין", "עוברין", "בין", "בעלי", "מומין", "קבועין", "חולקין", "ואוכלין", "אבל", "לא", "מקריבין"]
def paragraph9 : List String := ["כל", "שאינו", "ראוי", "לעבודה", "אינו", "חולק", "בבשר", "וכל", "שאין", "לו", "בבשר", "אין", "לו", "בעורות"]
def paragraph10 : List String := ["אפילו", "טמא", "בשעת", "זריקת", "דמים", "וטהור", "בשעת", "הקטר", "חלבים", "אינו", "חולק", "בבשר", "שנא'", "(ויקרא", "ז,", "לג)", "המקריב", "את", "דם", "השלמים", "[ואת", "החלב", "מבני", "אהרן]", "לו", "(יהיה)", "[תהיה", "שוק", "הימין", "למנה]:"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10

inductive State where
  | ready | immersed | incomplete | mourner | passingBlemish | lastingBlemish
  deriving DecidableEq
def serves (s : State) := decide (s = .ready)
def shares : State → Bool
  | .ready | .passingBlemish | .lastingBlemish => true
  | _ => false
def hides (s : State) (atBlood atFat : Bool) := shares s && atBlood && atFat

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 70).take 2 = ["מבני", "אהרן]"]) else
  false

theorem evening (s : State) :
    ((words.drop 5).take 5 = ["אינן", "חולקין", "בקדשים", "לאכול", "לערב"] ∧
     (words.drop 13).take 6 = ["ואינו", "מקריב", "ואינו", "חולק", "לאכול", "לערב"]) ∧
    (shares s = false ↔ s = .immersed ∨ s = .incomplete ∨ s = .mourner) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem exception (s : State) :
    ((words.drop 21).take 13 = ["בין", "בעלי", "מומין", "עוברין", "בין", "בעלי", "מומין", "קבועין", "חולקין", "ואוכלין", "אבל", "לא", "מקריבין"]) ∧
    ((shares s = true ∧ serves s = false) ↔ s = .passingBlemish ∨ s = .lastingBlemish) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem purityAtBothStages (s : State) :
    (inPassage «aaron» = true ∧
     (words.drop 41).take 7 = ["וכל", "שאין", "לו", "בבשר", "אין", "לו", "בעורות"] ∧
     (words.drop 49).take 8 = ["טמא", "בשעת", "זריקת", "דמים", "וטהור", "בשעת", "הקטר", "חלבים"]) ∧
    (hides s false true = false ∧ hides s true true = shares s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DistributionAtTheBloodService
