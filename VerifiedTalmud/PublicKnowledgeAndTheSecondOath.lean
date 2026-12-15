import VerifiedTalmud.Catalog
/-! 29a:2–7. Record breach of the first undertaking and the already vain second oath separately. Assume the time to eat has expired. Apply this count to denial of a known fact, separately from impossibility or conflicting undertakings. -/
namespace Talmud.PublicKnowledgeAndTheSecondOath
open Catalog

def paragraph2 : List String := ["מתני׳", "איזו", "היא", "שבועת", "שוא", "נשבע", "לשנות", "את", "הידוע", "לאדם", "אמר", "על", "העמוד", "של", "אבן", "שהוא", "של", "זהב", "ועל", "האיש", "שהוא", "אשה", "ועל", "האשה", "שהיא", "איש"]
def paragraph3 : List String := ["נשבע", "על", "דבר", "שאי", "אפשר", "לו", "אם", "לא", "ראיתי", "גמל", "שפורח", "באויר", "ואם", "לא", "ראיתי", "נחש", "כקורת", "בית", "הבד"]
def paragraph4 : List String := ["אמר", "לעדים", "בואו", "והעידוני", "שבועה", "שלא", "נעידך", "נשבע", "לבטל", "את", "המצוה", "שלא", "לעשות", "סוכה", "ושלא", "ליטול", "לולב", "ושלא", "להניח", "תפילין", "זו", "היא", "שבועת", "שוא", "שחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "פטור"]
def paragraph5 : List String := ["שבועה", "שאוכל", "ככר", "זו", "שבועה", "שלא", "אוכלנה", "הראשונה", "שבועת", "ביטוי", "והשניה", "שבועת", "שוא"]
def paragraph6 : List String := ["אכלה", "עבר", "על", "שבועת", "שוא", "לא", "אכלה", "עבר", "על", "שבועת", "ביטוי:"]
def paragraph7 : List String := ["גמ׳", "אמר", "עולא", "והוא", "שניכר", "לג'", "בני", "אדם:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev violations (ate : Bool) := (!ate,true)
abbrev known (witnesses : Nat) := 3 ≤ witnesses

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 102).take 1 = ["עולא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 1).take 4 = ["איזו", "היא", "שבועת", "שוא"] ∧
     (words.drop 76).take 7 = ["שבועה", "שאוכל", "ככר", "זו", "שבועה", "שלא", "אוכלנה"] ∧
     (words.drop 83).take 6 = ["הראשונה", "שבועת", "ביטוי", "והשניה", "שבועת", "שוא"] ∧
     (words.drop 89).take 11 = ["אכלה", "עבר", "על", "שבועת", "שוא", "לא", "אכלה", "עבר", "על", "שבועת", "ביטוי:"]) ∧
    ((violations a).2 = true ∧ ((violations a).1 = false ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 101).take 7 = ["אמר", "עולא", "והוא", "שניכר", "לג'", "בני", "אדם:"]) ∧
    (¬ known n ∧ known (n+1) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold known; omega

end Talmud.PublicKnowledgeAndTheSecondOath
