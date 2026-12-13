import VerifiedTalmud.Catalog
/-! 1:2:11. The five-word attribution occurs twice in the same paragraph. Each occurrence leads into a different sign. The spotting rule precedes the second attribution. The explanation about black spots follows that attribution and ends immediately before the discussion of quinces. -/
namespace Talmud.HaninaTwoRipeningSigns
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "חִינְנָא", "בַּר", "פַּפָּא", "חֲרוּבִין", "שִׁילְשׁוּלָן", "הוּא", "חֲנָטָן.", "וְכָל", "הַשְּׁחוֹרִין", "כְּגוֹן", "עִינְּבֵי", "הַדַּס", "וְעִינְּבֵי", "סְנֶה", "מִשֶּׁיִּנָּקֵידוּ.", "תַּנֵּי", "רִבִּי", "חִינְנָא", "בַּר", "פַּפָּא", "מִשֶׁיַּעֲשׂוּ", "נְקוּדוֹת", "נְקוּדוֹת", "שְׁחוֹרוֹת.", "הַפְּרִישִׂין", "אִיסָפַרְגְּלִין", "וְלָמָּה", "נִקְרָא", "שְׁמָן", "פְּרִישִׂין", "שֶׁאֵין", "לָךְ", "מִין", "אִילָן", "שֶׁהוּא", "פָּרִישׂ", "לִקְדֵירָה", "אֶלָּא", "זֶה", "בִּלְבָד."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 0).take 5).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 2).take 1 = ["חִינְנָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 0).take 6 = ["תַּנֵּי", "רִבִּי", "חִינְנָא", "בַּר", "פַּפָּא", "חֲרוּבִין"] ∧
     (words.drop 17).take 6 = ["תַּנֵּי", "רִבִּי", "חִינְנָא", "בַּר", "פַּפָּא", "מִשֶׁיַּעֲשׂוּ"]) ∧
    (hits = [0, 17]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 5).take 2 = ["חֲרוּבִין", "שִׁילְשׁוּלָן"] ∧
     (words.drop 16).take 1 = ["מִשֶּׁיִּנָּקֵידוּ."] ∧
     (words.drop 23).take 3 = ["נְקוּדוֹת", "נְקוּדוֹת", "שְׁחוֹרוֹת."] ∧
     (words.drop 26).take 1 = ["הַפְּרִישִׂין"]) ∧
    (5 < 16 ∧ 16 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 + 6 = 23 ∧ 23 + 3 = 26) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaninaTwoRipeningSigns
