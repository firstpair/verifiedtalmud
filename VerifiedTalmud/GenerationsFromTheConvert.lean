import VerifiedTalmud.Catalog
/-! 78a:4–6. Count the convert as generation one. All children are one descent step away. Fix the lineage and ignore other impediments. Steps measure descent from the convert. -/
namespace Talmud.GenerationsFromTheConvert
open Catalog

def paragraph4 : List String := ["ת\"ר", "אם", "נאמר", "בנים", "למה", "נאמר", "דורות", "ואם", "נאמר", "דורות", "למה", "נאמר", "בנים", "אם", "נאמר", "בנים", "ולא", "נאמר", "דורות", "הייתי", "אומר", "בן", "ראשון", "ושני", "אסור", "שלישי", "מותר", "לכך", "נאמר", "דורות"]
def paragraph5 : List String := ["ואם", "נאמר", "דורות", "ולא", "נאמר", "בנים", "הייתי", "אומר", "לאותן", "העומדים", "על", "הר", "סיני", "לכך", "נאמר", "בנים"]
def paragraph6 : List String := ["להם", "מהם", "מנה", "להם", "הלך", "אחר", "פסולן"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev admitted (steps _birthOrder : Nat) := 3 ≤ steps + 1

theorem textualCase (n : Nat) :
    ((words.drop 21).take 9 = ["בן", "ראשון", "ושני", "אסור", "שלישי", "מותר", "לכך", "נאמר", "דורות"]) ∧
    (¬ admitted 1 3 ∧ ¬ admitted 1 n) := by
  refine ⟨by decide, ?_⟩
  unfold admitted
  omega

theorem consequence (n b : Nat) :
    ((words.drop 38).take 8 = ["לאותן", "העומדים", "על", "הר", "סיני", "לכך", "נאמר", "בנים"] ∧
     (words.drop 46).take 3 = ["להם", "מהם", "מנה"]) ∧
    (admitted n b ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold admitted
  omega

end Talmud.GenerationsFromTheConvert
