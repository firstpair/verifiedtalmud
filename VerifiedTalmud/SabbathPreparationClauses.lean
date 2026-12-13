import VerifiedTalmud.Catalog
/-! 19:2:1. Each conditional has the same two-word opening and a different following verb. The middle clause immediately names wine and oil where the other two clauses place the time expression. -/
namespace Talmud.SabbathPreparationClauses
open Catalog

def words : List String := ["משנה:", "עוֹשִׂין", "כָּל", "צוֹרְכֵי", "מִילָה", "מוֹלִין", "וּפוֹרְעִין", "וּמוֹצְצִין", "וְנוֹתְנִין", "עָלֶיהָ", "אִסְפְּלָנִית", "וְכַמּוֹן.", "אִם", "לֹא", "שָׁחַק", "מֵעֶרֶב", "שַׁבָּת", "לוֹעֵס", "בְּשִׁינָּיו", "וְנוֹתֵן.", "אִם", "לֹא", "טָרַף", "יַיִן", "וָשֶׁמֶן", "נוֹתֵן", "זֶה", "לְעַצְמוֹ", "וְזֶה", "לְעַצְמוֹ.", "אֵין", "עוֹשִׂין", "לָהּ", "חָלֻק", "לְכַתְּחִילָּה", "אֲבָל", "כּוֹרֵךְ", "עָלֶיהָ", "סְמַרְטוּט.", "אִם", "לֹא", "הִתְקִין", "מֵעֶרֶב", "שַׁבָּת", "כּוֹרֵךְ", "עַל", "אֶצְבָּעוֹ", "וּמֵבִיא", "אֲפִילוּ", "מֵחָצֵר", "אַחֶרֶת:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 12).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


theorem textualCase  :
    ((words.drop 12).take 3 = ["אִם", "לֹא", "שָׁחַק"] ∧
     (words.drop 20).take 3 = ["אִם", "לֹא", "טָרַף"] ∧
     (words.drop 39).take 3 = ["אִם", "לֹא", "הִתְקִין"]) ∧
    (hits = [12, 20, 39]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["מֵעֶרֶב", "שַׁבָּת", "לוֹעֵס"] ∧
     (words.drop 23).take 2 = ["יַיִן", "וָשֶׁמֶן"] ∧
     (words.drop 42).take 3 = ["מֵעֶרֶב", "שַׁבָּת", "כּוֹרֵךְ"]) ∧
    (hits.headD 0 + 3 = 15 ∧ hits[1]?.getD 0 + 3 = 23 ∧ hits.getLast?.getD 0 + 3 = 42) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SabbathPreparationClauses
