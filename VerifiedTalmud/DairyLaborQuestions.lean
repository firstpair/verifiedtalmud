import VerifiedTalmud.Catalog
/-! 95a:3. Count the common two-word question even though the third question uses a different form of the verb. Check that the three category words at the ends of the answers are pairwise distinct. -/
namespace Talmud.DairyLaborQuestions
open Catalog

def words : List String := ["רב", "נחמן", "בר", "גוריא", "איקלע", "לנהרדעא", "בעו", "מיניה", "חולב", "משום", "מאי", "מיחייב", "אמר", "להו", "משום", "חולב", "מחבץ", "משום", "מאי", "מיחייב", "אמר", "להו", "משום", "מחבץ", "מגבן", "משום", "מאי", "חייב", "אמר", "להו", "משום", "מגבן", "אמרו", "ליה", "רבך", "קטיל", "קני", "באגמא", "הוה", "אתא", "שאיל", "בי", "מדרשא", "אמרו", "ליה", "חולב", "חייב", "משום", "מפרק", "מחבץ", "חייב", "משום", "בורר", "מגבן", "חייב", "משום", "בונה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 9).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


theorem textualCase  :
    ((words.drop 8).take 4 = ["חולב", "משום", "מאי", "מיחייב"] ∧
     (words.drop 16).take 4 = ["מחבץ", "משום", "מאי", "מיחייב"] ∧
     (words.drop 24).take 4 = ["מגבן", "משום", "מאי", "חייב"]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 12 = ["חולב", "חייב", "משום", "מפרק", "מחבץ", "חייב", "משום", "בורר", "מגבן", "חייב", "משום", "בונה"]) ∧
    (([words[48]?,words[52]?,words[56]?]).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DairyLaborQuestions
