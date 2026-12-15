import VerifiedTalmud.Catalog
/-! 1:4:5–6. The numbers are the rescues he performed and the sins he commits each day. He sold his donkey and gave the woman the price to free her imprisoned husband, so she would not sin; one such act makes him worthy. Rebbi Abbahu was shown that Pantokaka (who has no catalog entry) should pray. He listed five daily sins, but he too sold his bed to free a woman’s husband, and the verdict counts the rescue, not the five sins. -/
namespace Talmud.DonkeyDriverAndPantokakaPrayForRain
open Catalog

def paragraph5 : List String := ["אִיתְחֲמֵי", "לְרַבָּנִן.", "פַּלָּן", "חַמָּרָא", "יַצְלִי", "וּמִיטְרָא", "נְחַת.", "שַׁלְחוֹן", "רַבָּנִן", "וְאַיְיתוּנֵיהּ.", "אָמְרוּן", "לֵיהּ.", "מָה", "אוּמְנָךְ.", "אֲמַר", "לוֹן.", "חַמָּר", "אֲנָא.", "אָמְרוּן", "לֵיהּ.", "וּמַה", "טִיבוּ", "עֲבַדְתָּ.", "אֲמַר", "לוֹן.", "חַד", "זְמַן", "אוּגַרִית", "חַמְרִי", "לְחָדָא", "אִיתָה.", "וַהֲוָות", "בַּכְיָיה", "גַּו", "אִיסְרָטָה.", "וְאָמְרִית", "לָהּ.", "מַה", "לִיךְ.", "אָמְרָה", "לִי.", "בַּעֲלָהּ", "דְּהִיא", "אִיתְּתַא", "חֲבִישׁ", "וַאֲנָא", "בְעָיָיא", "מֵיחְמֵי", "מַה", "מֵיעֲבַד", "וּמַפְנִינֵיהּ.", "וְזָבְנִית", "חַמְרִי", "וְיָבִית", "לָהּ", "טִימִיתֵיהּ.", "וְאָמְרִית", "לָהּ.", "הָא", "לִיךְ.", "פְּנַיי", "בַּעֲלִיךְ", "וְלָא", "תַחַטִּיי.", "אָמְרִין", "לֵיהּ.", "כְּדַיי", "אַתְּ", "מַצְלַיָיא", "וּמִתְעַנְיָיא."]
def paragraph6 : List String := ["אִיתְחֲמֵי", "לְרִבִּי", "אַבָּהוּ.", "פַּנְטֳקַקָּה", "יַצְלִי", "וַאֲתֵי", "מִיטְרָא.", "שְׁלַח", "רִבִּי", "אַבָּהוּ", "וְאַיְיתִיתֵיהּ.", "אֲמַר", "לֵיהּ.", "מָה", "אוּמְנָךְ.", "אֲמַר", "לֵיהּ.", "חָמֵשׁ", "עֲבֵירָן", "הַהוּא", "גוֹבְרָא", "עֲבִיד", "בְּכָל", "יוֹם.", "מוֹגַר", "זַנְיָיתָא.", "מְשַׁפֵּר", "תֵיַיטְרוֹן.", "מְעִיל", "מָנֵיהוֹן", "לְבָנֵי.", "מְטַפֵּחַ", "וּמְרַקֵּד", "קֳדָמֵיהוֹן.", "וּמַקִּישׁ", "בְּבַבּוּלִיָיא", "קֳדָמֵיהוֹן.", "אֲמַר", "לֵיהּ.", "וּמַה", "טִיבוּ", "עֲבַדְתָּ.", "אֲמַר", "לֵיהּ.", "חַד", "זְמַן", "הֲוָה", "הַהוּא", "גַבְרָא", "מַשְׁפַּר", "תֵיַיטְרוֹן.", "אֲתַת", "חָדָא", "אִיתָא", "וְקָמַת", "לָהּ", "חוֹרֵי", "עֲמוּדָא.", "בַּכְיָיה.", "וְאָמְרִת", "לָהּ.", "מַה", "לִיךְ.", "וְאָמְרָה", "לִי.", "בַּעֲלָהּ", "דְּהַהִיא", "אִיתְּתַא", "חֲבִישׁ", "וַאֲנָא", "בְעָיָא", "מֵיחְמֵי", "מַה", "מִעֲבַד", "וּמַפְנִינֵהּ.", "וְזָבְנִית", "עַרְסִי", "וּפְרוֹס", "עַרְסִי", "וְיָבִית", "לָהּ", "טִימִיתֵיהּ.", "וְאָמְרִית", "לָהּ.", "הָא", "לִיךְ.", "פְּנַיי", "בַּעֲלִיךְ", "וְלָא", "תֵיחַטִּיי.", "אֲמַר", "לֵיהּ.", "כְּדַיי", "אַתְּ", "מַצְלַיָיא", "וּמִתְעַנְיָיא."]

def words : List String := paragraph5 ++ paragraph6
abbrev worthy (rescues sinsDaily : Nat) : Bool := decide (rescues ≥ 1)
abbrev sins : List String := ["renting prostitutes", "running the theater", "carrying their garments to the baths", "clapping and dancing", "playing the cymbals"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 77).take 3 = ["שְׁלַח", "רִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 51).take 4 = ["וְזָבְנִית", "חַמְרִי", "וְיָבִית", "לָהּ"]) ∧
    (worthy 1 0 = true ∧ worthy 0 s = false) := by
  refine ⟨by decide, ?_⟩
  simp [worthy]

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 87).take 6 = ["חָמֵשׁ", "עֲבֵירָן", "הַהוּא", "גוֹבְרָא", "עֲבִיד", "בְּכָל"]) ∧
    (sins.length = 5 ∧ worthy 1 sins.length = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DonkeyDriverAndPantokakaPrayForRain
