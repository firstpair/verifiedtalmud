import VerifiedTalmud.Catalog
/-! 87a:1–2. Follow the order of the three marriages after widowhood. The priest’s son sustains teruma and the surviving Levite’s son sustains tithe when that link ends. Only the Israelite’s son may still be living. While he lives she receives neither of the listed entitlements. -/
namespace Talmud.SuccessiveSonsAndThePriestlyHouse
open Catalog

def paragraph1 : List String := ["בת", "כהן", "שניסת", "לישראל", "לא", "תאכל", "בתרומה", "מת", "ולה", "הימנו", "בן", "לא", "תאכל", "בתרומה", "ניסת", "ללוי", "תאכל", "במעשר", "מת", "ולה", "הימנו", "בן", "תאכל", "במעשר", "ניסת", "לכהן", "תאכל", "בתרומה", "מת", "ולה", "הימנו", "בן", "תאכל", "בתרומה"]
def paragraph2 : List String := ["מת", "בנה", "מכהן", "לא", "תאכל", "בתרומה", "מת", "בנה", "מלוי", "לא", "תאכל", "במעשר", "מת", "בנה", "מישראל", "חוזרת", "לבית", "אביה", "ועל", "זו", "נאמר", "(ויקרא", "כב,", "יג)", "ושבה", "אל", "בית", "אביה", "כנעוריה", "מלחם", "אביה", "תאכל:"]

def words : List String := paragraph1 ++ paragraph2
inductive Food159 where | teruma | tithe | neither deriving DecidableEq
open Food159
abbrev food159 (priest levite israelite : Bool) := if priest then teruma else if levite then tithe else if israelite then neither else teruma

theorem textualCase  :
    ((words.drop 14).take 4 = ["ניסת", "ללוי", "תאכל", "במעשר"] ∧
     (words.drop 24).take 4 = ["ניסת", "לכהן", "תאכל", "בתרומה"] ∧
     (words.drop 34).take 6 = ["מת", "בנה", "מכהן", "לא", "תאכל", "בתרומה"]) ∧
    (food159 true true true = teruma ∧ food159 false true true = tithe) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 40).take 6 = ["מת", "בנה", "מלוי", "לא", "תאכל", "במעשר"] ∧
     (words.drop 46).take 6 = ["מת", "בנה", "מישראל", "חוזרת", "לבית", "אביה"]) ∧
    ((food159 false false i = teruma ↔ i = false) ∧ (food159 false false i = neither ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SuccessiveSonsAndThePriestlyHouse
