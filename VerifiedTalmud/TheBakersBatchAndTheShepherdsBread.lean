import VerifiedTalmud.Catalog
/-! 1:5:1. Compare a baker’s qualifying batch intended for distribution with two separately owned contributions. Even when the pooled amount suffices, neither owner qualifies if each is below the measure. In order, record ḥallah, eruv, participation, blessing, invitation, festival preparation, Passover and food impurity susceptibility. The Hebrew explicitly negates blessing and invitation where the aligned English omits them. Only the last entry stays true. -/
namespace Talmud.TheBakersBatchAndTheShepherdsBread
open Catalog

def words : List String := ["משנה:", "נַחְתּוֹם", "שֶׁעָשָׂה", "שְׂאוֹר", "לְחַלֵּק", "חַיָיב", "בַּחַלָּה", "וְנָשִׁים", "שֶׁנָּתְנוּ", "לְנַחְתּוֹם", "לַעֲשׂוֹת", "לָהֶם", "שְׂאוֹר", "אִם", "אֵין", "בְּשֶׁל", "אַחַת", "מֵהֶן", "כְּשִׁיעוּר", "פְּטוּרָה", "מִן", "הַחַלָּה.", "עִיסַּת", "הַכְּלָבִים", "בִּזְמָן", "שֶׁהָרוֹעִים", "אוֹכְלִין", "מִמֶּנָּהּ", "חַיֶיבֶת", "בַּחַלָּה", "וּמְעָרְבִין", "בָהּ", "וּמִשְׁתַּתְּפִין", "בָּהּ", "וּמְבָרְכִין", "עָלֶיהָ", "וּמְזַמְּנִין", "עָלֶיהָ", "וְנַעֲשֵׂית", "בְּיוֹם", "טוֹב", "וְיוֹצֵא", "בָהּ", "אָדָם", "חוֹבָתוֹ", "בַּפֶּסַח.", "וְאִים", "אֵין", "הָרוֹעִים", "אוֹכְלִין", "מִמֶּנָּהּ", "אֵינָהּ", "חַיֶיבֶת", "בַּחַלָּה", "וְאֵין", "מְעָרְבִין", "בָהּ", "וְאֵין", "מִשְׁתַּתְּפִין", "בָּהּ", "וְאֵין", "מְבָרְכִין", "עָלֶיהָ", "וְאֵין", "מְזַמְּנִין", "עָלֶיהָ", "וְאֵינָהּ", "נַעֲשֵׂית", "בְּיוֹם", "טוֹב", "וְאֵין", "אָדָם", "יוֹצֵא", "בָהּ", "חוֹבָתוֹ", "בַּפֶּסַח.", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "מִטָּמֵא", "טוּמְאַת", "אוֹכְלִין."]

abbrev separate1034 (a b threshold : Nat) := threshold ≤ a ∨ threshold ≤ b
abbrev consequences1034 (eaten : Bool) := [eaten,eaten,eaten,eaten,eaten,eaten,eaten,true]

theorem textualCase (a b t : Nat) :
    ((words.drop 1).take 6 = ["נַחְתּוֹם", "שֶׁעָשָׂה", "שְׂאוֹר", "לְחַלֵּק", "חַיָיב", "בַּחַלָּה"] ∧
     (words.drop 13).take 9 = ["אִם", "אֵין", "בְּשֶׁל", "אַחַת", "מֵהֶן", "כְּשִׁיעוּר", "פְּטוּרָה", "מִן", "הַחַלָּה."]) ∧
    (t ≤ a + b → (¬ separate1034 a b t ↔ a < t ∧ b < t)) := by
  refine ⟨by decide, ?_⟩
  unfold separate1034
  omega

theorem consequence (e : Bool) :
    ((words.drop 24).take 6 = ["בִּזְמָן", "שֶׁהָרוֹעִים", "אוֹכְלִין", "מִמֶּנָּהּ", "חַיֶיבֶת", "בַּחַלָּה"] ∧
     (words.drop 60).take 6 = ["וְאֵין", "מְבָרְכִין", "עָלֶיהָ", "וְאֵין", "מְזַמְּנִין", "עָלֶיהָ"] ∧
     (words.drop 76).take 7 = ["בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "מִטָּמֵא", "טוּמְאַת", "אוֹכְלִין."]) ∧
    ((consequences1034 e).getLast? = some true ∧ (consequences1034 e).take 7 = List.replicate 7 e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheBakersBatchAndTheShepherdsBread
