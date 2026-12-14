import VerifiedTalmud.Catalog
/-! 67a:11. Take ten as the target for the public announcement, without making an audience a condition of acquisition. Recruiting in two stages leaves the same shortfall as counting all arrivals together. -/
namespace Talmud.ShmuelTenWitnessAudience
open Catalog

def words : List String := ["זו", "ולא", "ס\"ל", "הא", "א\"ל", "שמואל", "לרב", "חנא", "בגדתאה", "פוק", "אייתי", "לי", "בי", "עשרה", "דאימא", "לך", "באנפייהו", "המזכה", "לעובר", "קנה", "אלא", "זו", "וס\"ל", "מאי", "קמ\"ל", "דפליגי", "רבנן", "עליה", "דרבי", "יוסי"]

def audienceShortfall (present : Nat) := 10 - present

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 1 = ["יוסי"]) else
  false

theorem textualCase (n k : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 5).take 1 = ["שמואל"] ∧
     (words.drop 9).take 5 = ["פוק", "אייתי", "לי", "בי", "עשרה"]) ∧
    (audienceShortfall n ≤ k ↔ 10 ≤ n + k) := by
  refine ⟨by decide, ?_⟩
  unfold audienceShortfall
  omega

theorem consequence (n k : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 6 = ["דאימא", "לך", "באנפייהו", "המזכה", "לעובר", "קנה"]) ∧
    (audienceShortfall (n+k) = audienceShortfall n - k) := by
  refine ⟨by decide, ?_⟩
  unfold audienceShortfall
  omega

end Talmud.ShmuelTenWitnessAudience
