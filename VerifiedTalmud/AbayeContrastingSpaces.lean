import VerifiedTalmud.Catalog
/-! 167a:5–6. Count the common narrative frame in the two successive document hearings before Abaye. The texts differ at the adjective immediately following the repeated formula, then share a four-word continuation. -/
namespace Talmud.AbayeContrastingSpaces
open Catalog

def paragraph5 : List String := ["ההוא", "דהוה", "כתיב", "ביה", "תילתא", "בפרדיסא", "אזל", "מחקיה", "לגגיה", "דבי\"ת", "וכרעיה", "ושויה", "ופרדיסא", "אתא", "לקמיה", "דאביי", "אמר", "ליה", "מאי", "טעמא", "רויח", "ליה", "עלמא", "להאי", "וי\"ו", "כפתיה", "ואודי"]
def paragraph6 : List String := ["ההוא", "דהוה", "כתב", "ביה", "מנת", "ראובן", "ושמעון", "אחי", "הוה", "להו", "אחא", "דשמיה", "אחי", "אזל", "כתב", "ביה", "וי'ו", "ושויה", "ואחי", "אתא", "לקמיה", "דאביי", "אמר", "ליה", "מאי", "טעמא", "דחיק", "ליה", "עלמא", "להאי", "וי\"ו", "כולי", "האי", "כפתיה", "ואודי"]

def words : List String := paragraph5 ++ paragraph6
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 13).take 7).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 15).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 20).take 5 = ["רויח", "ליה", "עלמא", "להאי", "וי\"ו"] ∧
     (words.drop 53).take 5 = ["דחיק", "ליה", "עלמא", "להאי", "וי\"ו"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 13).take 7 = ["אתא", "לקמיה", "דאביי", "אמר", "ליה", "מאי", "טעמא"] ∧
     (words.drop 53).take 5 = ["דחיק", "ליה", "עלמא", "להאי", "וי\"ו"]) ∧
    (hits = [20-7, 53-7] ∧ ((words.drop 20).take 5).drop 1 = ((words.drop 53).take 5).drop 1 ∧ words[20]? ≠ words[53]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeContrastingSpaces
