import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:5:6, 3:5:7. Model the asymmetry in the question before Yose. Departure is public, redemption goes unreported. Ask which histories an observer can distinguish. In the question put to Mana record reuse of the original money and exposure to lashes for each of two sums. Keep the two stages of impurity fixed. Yonah then asks about purchase. -/
namespace Talmud.PublicDepartureAndHiddenRedemption
open Catalog

def paragraph6 : List String := ["רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָּא", "בָּעֵא", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "נִטְמָא", "חוּץ", "לִירוּשָׁלֵם", "וְנִכְנַס", "לֹא", "יֵצֵא", "שֶׁלֹּא", "יְהוּ", "אוֹמְרִין", "רָאִינוּ", "מַעֲשֵׂר", "שֵׁינִי", "נִכְנַס", "לִירוּשָׁלֵם", "וְיוֹצֵא.", "קוֹל", "יוֹצֵא", "לְיוֹצֵא.", "וְאֵֵין", "קוֹל", "יוֹצֵא", "לְפָדוּי."]
def paragraph7 : List String := ["רִבִּי", "חִיָיה", "בַּר", "אָדָא", "בָּעֵא", "קוֹמֵי", "רִבִּי", "מָנָא", "נִטְמָא", "בִּוְלַד", "הַטּוּמְאָה", "וּפְדָיוֹ", "וְחָזַר", "וְנִיטְמָא", "בְּאַב", "הַטּוּמְאָה.", "נֹאמַר", "אִם", "הָיוּ", "הַמָּעוֹת", "הָרִאשׁוֹנוֹת", "קַיָימוֹת", "מְחַלֵּל", "עֲלֵיהֶן", "וְאִם", "לָאו", "אֵינוֹ", "מְחַלֵּל", "עֲלֵיהֶן.", "וְאֵין", "לוֹקִין", "לֹא", "עַל", "הַמָּעוֹת", "הָרִאשׁוֹנוֹת", "וְלֹא", "עַל", "הַמָּעוֹת", "הַשְּׁנִיּוֹת.", "רִבִּי", "יוֹנָה", "בָעֵי", "אַף", "לְלוֹקֵחַ", "כֵּן.", "אָמַר", "רִבִּי", "מָנָא", "מְחִיצָה", "תוֹפֶסֶת", "וְהַלּוֹקֵחַ", "תוֹפֵס.", "כְּשֵׁם", "שֶׁנֶּאֱמַר", "בִּמְחִיצָתָהּ", "כָּךְ", "נֶאֱמַר", "בְּלוֹקֵחַ."]
def words : List String := paragraph6 ++ paragraph7

def observed (left redeemed : Bool) := (left, redeemed && false)
def useOriginal (available : Bool) := available
def outcome (available : Bool) := (useOriginal available,false,false)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jacob-the-southerner» then decide ((words.drop 0).take 3 = ["רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָּא"]) else
  if p = «yose-second-tithe» then decide ((words.drop 4).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי"]) else
  if p = «mana-second-tithe» then decide ((words.drop 34).take 3 = ["קוֹמֵי", "רִבִּי", "מָנָא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 68).take 3 = ["רִבִּי", "יוֹנָה", "בָעֵי"]) else
  false

theorem whatIsPublic (a b c d : Bool) :
    (inPassage «rebbi-jacob-the-southerner» = true ∧
     inPassage «yose-second-tithe» = true ∧
     (words.drop 0).take 7 = ["רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָּא", "בָּעֵא", "קוֹמֵי", "רִבִּי", "יוֹסֵי"] ∧
     (words.drop 22).take 7 = ["קוֹל", "יוֹצֵא", "לְיוֹצֵא.", "וְאֵֵין", "קוֹל", "יוֹצֵא", "לְפָדוּי."]) ∧
    (observed a b = observed c d ↔ a = c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem remainingMoney (a : Bool) :
    (inPassage «mana-second-tithe» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 34).take 11 = ["קוֹמֵי", "רִבִּי", "מָנָא", "נִטְמָא", "בִּוְלַד", "הַטּוּמְאָה", "וּפְדָיוֹ", "וְחָזַר", "וְנִיטְמָא", "בְּאַב", "הַטּוּמְאָה."] ∧
     (words.drop 46).take 12 = ["אִם", "הָיוּ", "הַמָּעוֹת", "הָרִאשׁוֹנוֹת", "קַיָימוֹת", "מְחַלֵּל", "עֲלֵיהֶן", "וְאִם", "לָאו", "אֵינוֹ", "מְחַלֵּל", "עֲלֵיהֶן."] ∧
     (words.drop 58).take 10 = ["וְאֵין", "לוֹקִין", "לֹא", "עַל", "הַמָּעוֹת", "הָרִאשׁוֹנוֹת", "וְלֹא", "עַל", "הַמָּעוֹת", "הַשְּׁנִיּוֹת."] ∧
     (words.drop 68).take 6 = ["רִבִּי", "יוֹנָה", "בָעֵי", "אַף", "לְלוֹקֵחַ", "כֵּן."]) ∧
    (outcome a = (true,false,false) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PublicDepartureAndHiddenRedemption
