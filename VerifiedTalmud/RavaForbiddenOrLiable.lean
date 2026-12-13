import VerifiedTalmud.Catalog
/-! 99a:2–3. Test the inference offered in support of Rava. Assume liability implies prohibition. The objection supplies a prohibited but exempt possibility. The two implications have different truth values under the admitted premise exactly for prohibition without liability. -/
namespace Talmud.RavaForbiddenOrLiable
open Catalog

def paragraph2 : List String := ["ובלבד", "שלא", "יוציא", "חוץ:", "הא", "הוציא", "חייב", "חטאת", "לימא", "מסייע", "ליה", "לרבא", "דאמר", "רבא", "המעביר", "חפץ", "מתחילת", "ארבע", "לסוף", "ארבע", "והעבירו", "דרך", "עליו", "חייב"]
def paragraph3 : List String := ["מי", "קתני", "אם", "הוציא", "חייב", "חטאת", "דילמא", "אם", "הוציא", "פטור", "אבל", "אסור"]

def words : List String := paragraph2 ++ paragraph3
abbrev compatible (forbidden liable : Bool) := liable = true → forbidden = true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 4 = ["הא", "הוציא", "חייב", "חטאת"] ∧
     (words.drop 30).take 6 = ["דילמא", "אם", "הוציא", "פטור", "אבל", "אסור"]) ∧
    ((compatible f true ∧ compatible f false) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 6 = ["מי", "קתני", "אם", "הוציא", "חייב", "חטאת"] ∧
     (words.drop 33).take 3 = ["פטור", "אבל", "אסור"]) ∧
    ((compatible f l ∧ ¬ compatible l f) ↔ f = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.RavaForbiddenOrLiable
