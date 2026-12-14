import VerifiedTalmud.Catalog
/-! 3:1:3–4. Rabbi Yose rejects the derivation that Rabbi Yirmeya reports in Rabbi Pedat’s name. Which Rabbi Yose is meant is not modeled. Number the steps of the rite. Waving comes before bringing near. -/
namespace Talmud.WavingBeforeBringingNear
open Catalog

def paragraph3 : List String := ["אָמַר", "רִבִּי", "יוֹסֵי.", "בְּכָל", "אָתָר", "הָדָא", "הִיא", "מִילְתָה", "צְרִיכִין", "לְרַבָּנִן.", "מַהוּ", "מַגִּישׁ.", "גּוּפָהּ", "שֶׁלַּמִּנְחָה", "גּוּפָהּ", "שֶׁלַּכֵּלִי."]
def paragraph4 : List String := ["תְּנוּפוֹת", "מְנַיִין", "שֶׁהֵן", "קוֹדְמוֹת", "לָהַגָּשׁוֹת.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "פְדָת.", "מִסּוֹטָה", "לָמְדוּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "סוֹטָה", "לְחִידּוּשָׁהּ", "יָצָאת.", "וְדָבָר", "שֶׁהוּא", "יוֹצֵא", "לְחִידּוּשׁוֹ", "אֵין", "לְמֵידִין", "הִימֶּינּוּ.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "שָׁמַע", "לָהּ", "מִן", "הָדָא.", "זֹאת", "תּוֹרַת", "הַמִּנְחָה", "הַקְרֵב.", "הֵיכָן", "הִיא", "תְּנוּפָה.", "כְּבָר", "קָדְמָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "תִּיפְתָּר", "בִּמְנָחוֹת", "שֶׁאֵינָן", "טְעוּנוֹת", "תְּנוּפָה.", "וְלֵית", "שְׁמַע", "מִינָּהּ", "כְּלוּם.", "וַיי", "דָא", "אָמְרָה", "דְאָמְרִין", "וְהֵבֵאתָ", "לְרַבּוֹת", "מִנְחַת", "הָעוֹמֶר", "לָהַגָּשָׁה.", "וְהִקְרִיב.", "לְרַבּוֹת", "מִנְחַת", "סוֹטָה", "לָהַגָּשָׁה.", "וּכְתִיב", "בַּתְרֵיהּ", "וְהֵרִים.", "וְהֵיכָן", "הִיא", "תְּנוּפָה.", "כְּבָר", "קָדְמָה."]

def words : List String := paragraph3 ++ paragraph4
abbrev canTeach (novel : Bool) := !novel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 22).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-pedat» then decide ((words.drop 25).take 1 = ["פְדָת."]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 42).take 3 = ["בּוּן", "בַּר", "חִיָיה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-pedat» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 31).take 10 = ["סוֹטָה", "לְחִידּוּשָׁהּ", "יָצָאת.", "וְדָבָר", "שֶׁהוּא", "יוֹצֵא", "לְחִידּוּשׁוֹ", "אֵין", "לְמֵידִין", "הִימֶּינּוּ."]) ∧
    (canTeach n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (w g : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-pedat» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 16).take 5 = ["תְּנוּפוֹת", "מְנַיִין", "שֶׁהֵן", "קוֹדְמוֹת", "לָהַגָּשׁוֹת."]) ∧
    (w = 1 → g = 2 → w < g) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WavingBeforeBringingNear
