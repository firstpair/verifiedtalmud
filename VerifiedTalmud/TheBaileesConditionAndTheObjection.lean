import VerifiedTalmud.Catalog
/-! 94a:2–4. Assume no conflict with a Torah provision and hold other requirements fixed. Before means the condition precedes the act. Assume a feasible waiver stated first. The objection asks whether the conflict classification can coexist with its validity. -/
namespace Talmud.TheBaileesConditionAndTheObjection
open Catalog

def paragraph2 : List String := ["מתני׳", "מתנה", "שומר", "חנם", "להיות", "פטור", "משבועה", "והשואל", "להיות", "פטור", "מלשלם", "נושא", "שכר", "והשוכר", "להיות", "פטורין", "משבועה", "ומלשלם", "כל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל"]
def paragraph3 : List String := ["וכל", "תנאי", "שיש", "מעשה", "בתחילתו", "תנאו", "בטל", "וכל", "שאפשר", "לו", "לקיימו", "בסופו", "והתנה", "עמו", "מתחילתו", "תנאו", "קיים:"]
def paragraph4 : List String := ["גמ׳", "אמאי", "מתנה", "על", "מה", "שכתוב", "בתורה", "הוא", "וכל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev stands (before possible contradicts : Bool) := before && possible && !contradicts

theorem textualCase (b p : Bool) :
    ((words.drop 26).take 7 = ["וכל", "תנאי", "שיש", "מעשה", "בתחילתו", "תנאו", "בטל"] ∧
     (words.drop 33).take 10 = ["וכל", "שאפשר", "לו", "לקיימו", "בסופו", "והתנה", "עמו", "מתחילתו", "תנאו", "קיים:"]) ∧
    (stands b p false = true ↔ b = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

theorem consequence (c : Bool) :
    ((words.drop 1).take 6 = ["מתנה", "שומר", "חנם", "להיות", "פטור", "משבועה"] ∧
     (words.drop 44).take 7 = ["אמאי", "מתנה", "על", "מה", "שכתוב", "בתורה", "הוא"] ∧
     (words.drop 51).take 8 = ["וכל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל"]) ∧
    (stands true true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheBaileesConditionAndTheObjection
