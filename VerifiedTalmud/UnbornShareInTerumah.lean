import VerifiedTalmud.Catalog
/-! 7:3:1. In Rabbi Yose’s case the unborn heir’s share blocks the household slaves from eating terumah even where the other interests would permit it. The share never creates permission. If the share alone is disqualifying, changing the mother’s background cannot change this result. This is the implication raised by the interlocutors. -/
namespace Talmud.UnbornShareInTerumah
open Catalog

def words : List String := ["משנה:", "בַּת", "יִשְׂרָאֵל", "שֶׁנִּישֵּׂאת", "לְכֹהֵן", "וּמֶת", "וְהִנִּיחָהּ", "מְעוּבֶּרֶת", "לֹא", "יֹאכְלוּ", "עֲבָדֶיהָ", "בַּתְּרוּמָה", "מִפְּנֵי", "חֶלְקוֹ", "שֶׁלָּעוּבָּר.", "הָעוּבָּר", "פּוֹסֵל", "וְאֵינוֹ", "מַאֲכִיל", "דִּבְרֵי", "רִבִּי", "יוֹסֵי.", "אָמְרוּ", "לוֹ", "מֵאַחַר", "שֶׁהֵיעַדְתָּה", "בָנוּ", "עַל", "בַּת", "יִשְׂרָאֵל", "לְכֹהֵן", "וְאַף", "בַּת", "כֹּהֵן", "לְכֹהֵן", "וּמֵת", "וְהִנִּיחָהּ", "מְעוּבֶּרֶת", "לֹא", "יֹאכְלוּ", "עֲבָדֶיהָ", "בַּתְּרוּמָה", "מִפְּנֵי", "חֶלְקוֹ", "שֶׁלָּעוּבָּר."]

def byShare (otherwiseEligible unbornShare : Bool) := otherwiseEligible && !unbornShare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (e h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 7 = ["לֹא", "יֹאכְלוּ", "עֲבָדֶיהָ", "בַּתְּרוּמָה", "מִפְּנֵי", "חֶלְקוֹ", "שֶׁלָּעוּבָּר."] ∧
     (words.drop 15).take 4 = ["הָעוּבָּר", "פּוֹסֵל", "וְאֵינוֹ", "מַאֲכִיל"]) ∧
    (byShare e true = false ∧ (byShare e h = true → e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 7 = ["בַּת", "יִשְׂרָאֵל", "לְכֹהֵן", "וְאַף", "בַּת", "כֹּהֵן", "לְכֹהֵן"] ∧
     (words.drop 12).take 3 = ["מִפְּנֵי", "חֶלְקוֹ", "שֶׁלָּעוּבָּר."]) ∧
    (byShare a true = byShare b true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UnbornShareInTerumah
