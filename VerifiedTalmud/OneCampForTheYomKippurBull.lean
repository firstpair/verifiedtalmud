import VerifiedTalmud.Catalog
/-! 68a:4–5. The flag marks the bull and goat of Yom Kippur; the number counts the camps they have left. The verse “outside the camp” is read as one camp for them. Other burned bulls are taken out of three camps; for these the baraita rules that impurity begins once they leave one camp. -/
namespace Talmud.OneCampForTheYomKippurBull
open Catalog

def paragraph4 : List String := ["מאימתי", "מטמאין", "בגדים", "תנו", "רבנן", "(ויקרא", "טז,", "כז)", "יוציא", "אל", "מחוץ", "למחנה", "ושרפו"]
def paragraph5 : List String := ["להלן", "אתה", "נותן", "להם", "שלש", "מחנות", "וכאן", "אתה", "נותן", "להם", "מחנה", "אחת", "אם", "כן", "למה", "נאמר", "מחוץ", "למחנה", "לומר", "לך", "כיון", "שיצא", "חוץ", "למחנה", "אחת", "מטמאים", "בגדים"]

def words : List String := paragraph4 ++ paragraph5
abbrev garmentsImpure (yomKippurBull : Bool) (campsLeft : Nat) : Bool := if yomKippurBull then 1 ≤ campsLeft else 3 ≤ campsLeft

theorem textualCase  :
    ((words.drop 8).take 5 = ["יוציא", "אל", "מחוץ", "למחנה", "ושרפו"]) ∧
    (garmentsImpure true 1 = true ∧ garmentsImpure true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 7 = ["כיון", "שיצא", "חוץ", "למחנה", "אחת", "מטמאים", "בגדים"]) ∧
    (garmentsImpure true 1 = true ∧ garmentsImpure false 1 = false ∧ garmentsImpure false 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneCampForTheYomKippurBull
