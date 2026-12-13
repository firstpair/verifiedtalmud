import VerifiedTalmud.Catalog
/-! 93a:8. The opening comparison uses Yannai’s name once and the immediately following narrative names him again. Both occurrences precede the description of the regular delivery. The report of nonarrival ends immediately before the five-word action clause. The approach to Hiyya follows the completed clause. This distinguishes the delayed arrival from the ensuing visit. -/
namespace Talmud.YannaiAndTheDelayedBasket
open Catalog

def words : List String := ["רבי", "ינאי", "כרבי", "חייא", "דרבי", "ינאי", "הוה", "ליה", "אריסא", "דהוה", "מייתי", "ליה", "כנתא", "דפירי", "כל", "מעלי", "שבתא", "ההוא", "יומא", "נגה", "ליה", "ולא", "אתא", "שקל", "עשר", "מפירי", "דביתיה", "עלייהו", "אתא", "לקמיה", "דרבי", "חייא"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 1).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 1 = ["ינאי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 1 = ["חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 4 = ["רבי", "ינאי", "כרבי", "חייא"] ∧
     (words.drop 4).take 5 = ["דרבי", "ינאי", "הוה", "ליה", "אריסא"] ∧
     (words.drop 14).take 3 = ["כל", "מעלי", "שבתא"]) ∧
    (hits = [1,5] ∧ hits.getLast?.getD 0 < 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 19).take 4 = ["נגה", "ליה", "ולא", "אתא"] ∧
     (words.drop 23).take 5 = ["שקל", "עשר", "מפירי", "דביתיה", "עלייהו"] ∧
     (words.drop 28).take 4 = ["אתא", "לקמיה", "דרבי", "חייא"]) ∧
    (19 + 4 = 23 ∧ 23 + 5 = 28) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YannaiAndTheDelayedBasket
