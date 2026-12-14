import VerifiedTalmud.Catalog
/-! 2:2:1–2. The first flag marks a misstatement; the second marks that the truth turned out better for her. Rebbi Simeon is taken as the Tanna Simeon bar Yoḥai, the Rebbi Simeon of the Mishnah. The first flag marks that she acquired only the contents; then only the contents count. The other flags mark the worth of the contents and of cup and contents together. -/
namespace Talmud.CupOfWineThatWasHoney
open Catalog

def paragraph1 : List String := ["משנה:", "הִתְקַדְּשִׁי", "לִי", "בְּכוֹס", "זֶה", "שֶׁל", "יַיִן", "וְנִמְצָא", "שֶׁל", "דְּבַשׁ.", "שֶׁל", "דְּבַשׁ", "וְנִמְצָא", "שֶׁל", "יַיִן.", "בְּדֵינָר", "זֶה", "שֶׁל", "כֶּסֶף", "וְנִמְצָא", "שֶׁל", "זָהָב.", "שֶׁל", "זָהָב", "וְנִמְצָא", "שֶׁל", "כֶּסֶף.", "עַל", "מְנָת", "שֶׁאֲנִי", "עָנִי", "וְנִמְצָא", "עָשִׁיר.", "עָשִׁיר", "וְנִמְצָא", "עָנִי.", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אִם", "הִטְעָהּ", "לִשְׁבָח", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת.", "עַל", "מְנָת", "שֶׁאֲנִי", "כֹהֵן", "וְנִמְצָא", "לֵוִי.", "לֵוִי", "וְנִמְצָא", "כֹהֵן.", "נָתִין", "וְנִמְצָא", "מַמְזֵר.", "מַמְזֵר", "וְנִמְצָא", "נָתִין.", "בֶּן", "עִיר", "וְנִמְצָא", "בֶּן", "כָּרַךְ.", "בֶּן", "כָּרַךְ", "וְנִמְצָא", "בֶּן", "עִיר.", "עַל", "מְנָת", "שֶׁבֵּיתִי", "קָרוֹב", "לַמֶּרְחָץ", "וְנִמְצָא", "רָחוֹק.", "רָחוֹק", "וְנִמְצָא", "קָרוֹב.", "עַל", "מְנָת", "שֶׁיֵּשׁ", "לִי", "בַת", "אוֹ", "שִׁפְחָה", "מְגוּדֶּלֶת", "וְאֵין", "לוֹ.", "עַל", "מְנָת", "שֶׁאֵין", "לִי", "וְיֵשׁ", "לוֹ.", "עַל", "מְנָת", "שֶׁאֵין", "לִי", "בָנִים", "וְיֵשׁ", "לוֹ.", "עַל", "מְנָת", "שֶׁיֵּשׁ", "לִי", "וְאֵין", "לוֹ.", "וְעַל", "כּוּלָּם", "אַף", "עַל", "פִּי", "שֶׁאָמְרָה", "בְּלִבִּי", "הָיְתָה", "לְהִתְקַדֵּשׁ", "לוֹ", "אַף", "עַל", "פִּי", "כֵן", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "וְכֵן", "הִיא", "שֶׁהִיטְעַתּוּ."]
def paragraph2 : List String := ["הלכה:", "הִתְקַדְּשִׁי", "לִי", "בְּכוֹס", "זֶה", "שֶׁלְּיַיִן", "כול׳.", "בְּכוֹס", "זֶה.", "וּבְמַה", "שֶׁבְּתוֹכוֹ", "שָׁוֶה", "פְרוּטָה", "מִתְקַדֶּשֶׁת.", "וְאִם", "לָאו", "אֵינָהּ", "מִתְקַדֶּשֶׁת.", "זְכֵה", "בוֹ", "וּבְמַה", "שֶׁבְּתוֹכוֹ.", "אִם", "יֵשׁ", "בְּמָה", "שֶׁבְּתוֹכוֹ", "שָׁוֶה", "פְרוּטָה", "מִתְקַדֶּשֶׁת", "וְאִם", "לָאו", "אֵינָהּ", "מִתְקַדֶּשֶׁת.", "לֹא", "זָכָת", "אֶלָּא", "בְּמַה", "שֶׁבְּתוֹכוֹ", "בִּלְבַד."]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothedSimeon (misstated improvedOutcome : Bool) := !misstated || improvedOutcome
abbrev betrothedByCup (contentsOnly contentsWorth cupAndContentsWorth : Bool) := if contentsOnly then contentsWorth else cupAndContentsWorth

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 38).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 41).take 6 = ["אִם", "הִטְעָהּ", "לִשְׁבָח", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת."]) ∧
    (betrothedSimeon true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c x : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 163).take 6 = ["לֹא", "זָכָת", "אֶלָּא", "בְּמַה", "שֶׁבְּתוֹכוֹ", "בִּלְבַד."]) ∧
    (betrothedByCup true c x = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases x <;> decide

end Talmud.CupOfWineThatWasHoney
