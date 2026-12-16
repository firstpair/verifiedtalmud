import VerifiedTalmud.Catalog
/-! 86b:8–9. Use the sequence of marriages in this mishnah after all three husbands have died. The Israelite son blocks both entitlements regardless of the earlier sons. With all three initially alive, removing the youngest restores tithe, removing the next restores teruma, and losing the last ends both. -/
namespace Talmud.TheThreeSurvivingChildren
open Catalog

def paragraph8 : List String := ["מתני׳", "בת", "ישראל", "שניסת", "לכהן", "תאכל", "בתרומה", "מת", "ולה", "הימנו", "בן", "תאכל", "בתרומה", "ניסת", "ללוי", "תאכל", "במעשר", "מת", "ולה", "הימנו", "בן", "תאכל", "במעשר", "ניסת", "לישראל", "לא", "תאכל", "לא", "בתרומה", "ולא", "במעשר", "מת", "ולה", "הימנו", "בן", "לא", "תאכל", "לא", "בתרומה", "ולא", "במעשר"]
def paragraph9 : List String := ["מת", "בנה", "מישראל", "תאכל", "במעשר", "מת", "בנה", "מלוי", "תאכל", "בתרומה", "מת", "בנה", "מכהן", "לא", "תאכל", "לא", "בתרומה", "ולא", "במעשר"]

def words : List String := paragraph8 ++ paragraph9
abbrev share322 (priest levite israelite : Bool) := if israelite then "neither" else if levite then "tithe" else if priest then "teruma" else "neither"

theorem textualCase (p l : Bool) :
    ((words.drop 23).take 8 = ["ניסת", "לישראל", "לא", "תאכל", "לא", "בתרומה", "ולא", "במעשר"] ∧
     (words.drop 31).take 10 = ["מת", "ולה", "הימנו", "בן", "לא", "תאכל", "לא", "בתרומה", "ולא", "במעשר"]) ∧
    (share322 p l true = "neither") := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence  :
    ((words.drop 41).take 5 = ["מת", "בנה", "מישראל", "תאכל", "במעשר"] ∧
     (words.drop 46).take 5 = ["מת", "בנה", "מלוי", "תאכל", "בתרומה"] ∧
     (words.drop 51).take 9 = ["מת", "בנה", "מכהן", "לא", "תאכל", "לא", "בתרומה", "ולא", "במעשר"]) ∧
    ([share322 true true true, share322 true true false, share322 true false false, share322 false false false] = ["neither","tithe","teruma","neither"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeSurvivingChildren
