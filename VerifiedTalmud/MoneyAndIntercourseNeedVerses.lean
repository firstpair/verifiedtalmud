import VerifiedTalmud.Catalog
/-! 1:1:6–7. The flags mark the argument from the Hebrew slave girl being refuted by the sister-in-law and a verse being given. A refuted argument stands only with a verse. Rebbi Abin, who reports it, is not linked: the catalog has several bearers of that name. Money from “after he acquires” and intercourse from “and has relations with her,” once each. -/
namespace Talmud.MoneyAndIntercourseNeedVerses
open Catalog

def paragraph6 : List String := ["אָמַר", "רִבִּי", "אָבִין", "וְתַנֵּי", "חִזְקִיָּה.", "וְכִי", "יִקַּח.", "מַגִּיד", "שֶׁהִיא", "נִקְנֵית", "בְּכֶסֶף.", "וְדִין", "הוּא.", "מָה", "אִם", "עִבְרִיָּיה", "שֶׁאֵינָהּ", "נִקְנֵית", "בְּבִיאָה", "נִקְנֵית", "בְּכֶסֶף.", "זוֹ", "שֶׁהִיא", "נִקְנֵית", "בְּבִיאָה", "אֵינוֹ", "דִין", "שֶׁנִּקְנֵית", "בְּכֶסֶף.", "יְבָמָה", "תוֹכִיחַ.", "שֶׁהִיא", "נִקְנֵית", "בְּבִיאָה", "וְאֵינָהּ", "נִקְנֵית", "בְּכֶסֶף.", "אַף", "אַתָּה", "אַל", "תְּתַמֶּה", "עַל", "זוֹ", "שֶׁאַף", "עַל", "פִּי", "שֶׁהִיא", "נִקְנֵית", "בְּבִיאָה", "אֵינוֹ", "דִין", "שֶׁתִּקָּנֶה", "בְּכֶסֶף.", "תַּלְמוּד", "לוֹמַר", "כִּי", "יִקַּח.", "מַגִּיד", "שֶׁהִיא", "נִקְנֵית", "בְּכֶסֶף."]
def paragraph7 : List String := ["וּבְעָלָהּ.", "מַגִּיד", "שֶׁהִיא", "נִקְנֵית", "בְּבִיאָה.", "וְדִין", "הוּא.", "מָה", "אִם", "יְבָמָה", "שֶׁאֵינָהּ", "נִקְנֵית", "בְּכֶסֶף", "נִקְנֵית", "בְּבִיאָה.", "זוֹ", "שֶׁהִיא", "נִקְנֵית", "בְּכֶסֶף", "אֵינוֹ", "דִין", "שֶׁתִּקָּנֶה", "בְּבִיאָה.", "עִבְרִיָה", "תוֹכִיחַ.", "שֶׁהִיא", "נִקְנֵית", "בְּכֶסֶף", "וְאֵינָהּ", "נִקְנֵית", "בְּבִיאָה.", "אַף", "אַתָּה", "אַל", "תְּתַמֶּה", "עַל", "זוֹ", "שֶׁאַף", "עַל", "פִּי", "שֶׁהִיא", "נִקְנֵית", "בְּכֶסֶף", "לֹא", "תִקָּנֶה", "בְּבִיאָה.", "תַּלְמוּד", "לוֹמַר", "כִּי", "יִקַּח.", "מַגִּיד", "שֶׁהִיא", "נִקְנֵית", "בְּכֶסֶף.", "וּבְעָלָהּ.", "מַגִּיד", "שֶׁהִיא", "נִקְנֵית", "בְּבִיאָה."]

def words : List String := paragraph6 ++ paragraph7
abbrev inferenceStands (refuted verseGiven : Bool) : Bool := !refuted || verseGiven
abbrev modes (money intercourse : Nat) : Nat := money + intercourse

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 3).take 2 = ["וְתַנֵּי", "חִזְקִיָּה."]) else
  false

theorem textualCase (r v : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 29).take 2 = ["יְבָמָה", "תוֹכִיחַ."] ∧
     (words.drop 53).take 4 = ["תַּלְמוּד", "לוֹמַר", "כִּי", "יִקַּח."]) ∧
    (inferenceStands r v = false ↔ r = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases v <;> decide

theorem consequence (m i : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 84).take 8 = ["עִבְרִיָה", "תוֹכִיחַ.", "שֶׁהִיא", "נִקְנֵית", "בְּכֶסֶף", "וְאֵינָהּ", "נִקְנֵית", "בְּבִיאָה."]) ∧
    (m = 1 → i = 1 → modes m i = 2) := by
  refine ⟨by decide, ?_⟩
  unfold modes
  omega

end Talmud.MoneyAndIntercourseNeedVerses
