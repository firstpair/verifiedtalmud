import VerifiedTalmud.Catalog
/-! 4:1:16. The preceding paragraph introduces Ishmael’s kinship argument. Here model only the joint finding required in the anonymous continuation. Other conditions are held fixed. A conflict in the hypothetical arises when both findings are present and a related judge takes part. Quantify over both findings to test the proposed exclusion. -/
namespace Talmud.WhyTheWitnessAndJudgeCannotBeKin
open Catalog

def words : List String := ["וּמְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִין", "לַדַּיָינִין.", "הַגַּע", "עַצְמָךְ", "שֶׂהוּזָם", "אֶחָד", "מֵהֶן.", "כְּלוּם", "נֶהֱרַג", "עַד", "שֶׁיּוּזָם", "חֲבֵירוֹ.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "לֹא", "נִמְצָא", "נֶהֱרַג", "עַל", "פִּיו."]

def context4s1p15 : List String := ["כְּרִבִּי", "יִשְׁמָעֵאל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "וְשָׁפְטוּ", "הָעֵדָה", "בֵּין", "הַמַּכֶּה", "וגו׳.", "שֶׁלֹּא", "תְהֵא", "הָעֵדָה", "קְרוֹבָה", "לֹא", "לַמַּכֶּה", "וְלֹא", "לַמּוּכֶּה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "קְרוֹבִין", "לַנִּיכֶּה", "נִמְצְאוּ", "בֵית", "דִּין", "גּוֹאֲלֵי", "הַדָּם.", "מִיכָּן", "שֶׁלֹּא", "יְהוּ", "הַדַּיָינִין", "קְרוֹבִין", "לַנִּידּוֹנִין.", "וּמְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִים", "לַנִּידּוֹנִין.", "אָמְרָה", "תוֹרָה.", "הֲרוֹג", "עַל", "פִּי", "עֵדִים.", "הֲרוֹג", "עַל", "פִּי", "מַטִּין.", "מַה", "הַדַּיָינִין", "אֵינָן", "קְרוֹבִין", "לַנִּידּוֹנִין", "אַף", "הָעֵדִים", "כֵּן.", "מְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִין", "זֶה", "לָזֶה.", "הַגַּע", "עַצְמָךְ", "שֶׂהוּזְמוּ", "לֹא", "מִפִּיהֶן", "הֵן", "נֶהֱרָגִין."]
abbrev joint1820 (a b : Prop) := a ∧ b
abbrev conflict1820 (related a b : Prop) := related ∧ joint1820 a b
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context4s1p15.drop 3).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (a : Prop) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 5 = ["הַגַּע", "עַצְמָךְ", "שֶׂהוּזָם", "אֶחָד", "מֵהֶן."] ∧
     (words.drop 11).take 5 = ["כְּלוּם", "נֶהֱרַג", "עַד", "שֶׁיּוּזָם", "חֲבֵירוֹ."]) ∧
    ((joint1820 a True ∧ ¬joint1820 a False) ↔ a) := by
  refine ⟨by decide, ?_⟩
  simp [joint1820]

theorem consequence (r : Prop) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 6 = ["וּמְנַיִין", "שֶׁלֹּא", "יְהוּ", "הָעֵדִים", "קְרוֹבִין", "לַדַּיָינִין."] ∧
     (words.drop 16).take 9 = ["אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "לֹא", "נִמְצָא", "נֶהֱרַג", "עַל", "פִּיו."]) ∧
    ((∀ a b, ¬conflict1820 r a b) ↔ ¬r) := by
  refine ⟨by decide, ?_⟩
  constructor
  · exact fun h hr => h True True ⟨hr,trivial,trivial⟩
  · exact fun h _ _ c => h c.1

end Talmud.WhyTheWitnessAndJudgeCannotBeKin
