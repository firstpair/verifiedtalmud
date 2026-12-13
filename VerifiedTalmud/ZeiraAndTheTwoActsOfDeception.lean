import VerifiedTalmud.Catalog
/-! 3:1:2. Compare the ten-word verdict following the commission concerning betrothal with the one concerning a purchase. Both affirm acquisition and criticize the agent’s conduct in the same words. The two complete verdicts end before Zeira’s later observation. Their textual repetition cannot by itself extend the acquisition clause to every later example. -/
namespace Talmud.ZeiraAndTheTwoActsOfDeception
open Catalog

def words : List String := ["הלכה:", "הָאוֹמֵר", "לַחֲבֵירוֹ.", "צֵא", "וְקַדֵּשׁ", "לִי", "אִשָּׁה", "פְל׳", "כול׳.", "תַּנֵּי.", "הֲרֵי", "זֶה", "זָרִיז", "וְנִשְׂכָּר", "וְנִקְנָה", "הַמִּקַּח", "אֶלָּא", "שֶׁנָּהַג", "מִנְהַג", "רַמִּיּוּת.", "אַף", "לְמִידַּת", "הַדִּין", "כֵּן.", "הָאוֹמֵר", "לַחֲבֵירוֹ.", "צֵא", "וְקַח", "לִי", "מִקַּח", "פְלוֹנִי.", "וְהָלַךְ", "וּלְקָחוֹ", "לְעַצְמוֹ.", "הֲרֵי", "זֶה", "זָרִיז", "וְנִשְׂכָּר", "וְנִקְנָה", "הַמִּקַּח", "אֶלָּא", "שֶׁנָּהַג", "מִנְהַג", "רַמִּיּוּת.", "רִבִּי", "זְעִירָא", "מֵיקַל", "לְהוֹן", "דַּחֲמֵי", "לְחַבְרֵיהּ", "זְבִין", "זְבִינָא", "וּמַעֲלֶה", "לֵיהּ", "עֲלוֹי.", "אָמַר", "רִבִּי", "אָבוּן", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "אַף", "לְעוֹשֶׂה", "עֲלוֹי", "חֲבִילָה", "רַבָּנִין", "קְרֵיי", "עֲלוֹי", "לַמָּס", "מֵרֵעֵהוּ", "חָסֶד", "וְיִרְאַת", "שַׁדַּי", "יַעֲזוֹב."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 10).take 10).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 44).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 3).take 3 = ["צֵא", "וְקַדֵּשׁ", "לִי"] ∧
     (words.drop 26).take 3 = ["צֵא", "וְקַח", "לִי"] ∧
     (words.drop 14).take 6 = ["וְנִקְנָה", "הַמִּקַּח", "אֶלָּא", "שֶׁנָּהַג", "מִנְהַג", "רַמִּיּוּת."]) ∧
    (formula.length = 10 ∧ hits.length = 2 ∧ hits.headD 0 < 26 ∧ 26 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 16).take 4 = ["אֶלָּא", "שֶׁנָּהַג", "מִנְהַג", "רַמִּיּוּת."] ∧
     (words.drop 52).take 3 = ["וּמַעֲלֶה", "לֵיהּ", "עֲלוֹי."] ∧
     (words.drop 68).take 3 = ["לַמָּס", "מֵרֵעֵהוּ", "חָסֶד"]) ∧
    (hits.getLast?.getD 0 + formula.length ≤ 44) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeiraAndTheTwoActsOfDeception
