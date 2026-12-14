import VerifiedTalmud.Catalog
/-! 2:2:3. Count the shared three-word yarn description without requiring identical spellings in the following word. Check that the repeated openings occupy the two positions before the question in Yohanan’s account. -/
namespace Talmud.YohananFoundYarn
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "כְּלֵי", "אֶנְפּוֹרִיָּא", "אֵינוֹ", "חַיָיב", "לְהַכְרִיז.", "אָמְרָהּ", "רִבִּי", "יוֹחָנָן", "וְתַנֵּי", "לָהּ.", "וְאֵילּוּ", "הֵן.", "כְּגוֹן", "בַּדֵּי", "מְחָטִין", "וְצִינּוֹרִיּוֹת", "וּמַחֲרוֹזוֹת", "שֶׁלְּקַרְדּוּמוֹת.", "אֲמוֹרֵיהּ", "דְּרִבִּי", "יִצְחָק", "בַּר", "טֶּבְלַיי", "אַשְׁכָּח", "עֲזִיל", "כְּרִיךְ", "בְּמִקְטוֹרָה.", "אָתָא", "גַבֵּי", "רִבִּי", "יִצְחָק", "וְאוֹרֵי", "לֵיהּ", "כְּהָדָא", "דְרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "דְּמַתְנִיתָן.", "אֲמוֹרֵיהּ", "דְּרִבִּי", "יוֹחָנָן", "אַשְׁכָּח", "עֲזִיל", "כְּרִיךְ", "בְּמִקְטוֹרָא.", "אָתָא", "לְגַבֵּי", "רִבִּי", "יוֹחָנָן.", "אָמַר", "לֵיהּ.", "הֵן", "אַשְׁכַּחְתִּינֵיהּ.", "בְּסִימְטָא.", "בְּפַלָטְיָא.", "דּוּ", "בָעֵי", "מִיפְתְרִינָהּ", "כְּהָדָא", "דְרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "דְּמַתְנִיתָן."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 28).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 3).take 1 = ["אֶלְעָזָר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 28).take 4 = ["אַשְׁכָּח", "עֲזִיל", "כְּרִיךְ", "בְּמִקְטוֹרָה."] ∧
     (words.drop 47).take 4 = ["אַשְׁכָּח", "עֲזִיל", "כְּרִיךְ", "בְּמִקְטוֹרָא."]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 57).take 4 = ["הֵן", "אַשְׁכַּחְתִּינֵיהּ.", "בְּסִימְטָא.", "בְּפַלָטְיָא."]) ∧
    (hits = [28, 47] ∧ 47 < 57) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananFoundYarn
