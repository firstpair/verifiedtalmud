import VerifiedTalmud.Catalog
/-! 8:1:2–3. Reading 1 is namoshot and reading 2 is meshushot. Only the attribution stated in the paragraph is stored. A true flag marks gifts the poor care to collect. Rabbi Shimon ben Yoḥai derives that they are left for the poor and not for ravens and bats. -/
namespace Talmud.GleaningAfterTheGropers
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן", "לָמָּה", "נִקְרְאוּ", "שְׁמָן", "נְמוּשׁוֹת", "שֶׁהֵן", "בָּאוֹת", "בְּסוֹף.", "אַבָּא", "שָׁאוּל", "הָיָה", "קוֹרֵא", "אוֹתָן", "מְשׁוּשׁוֹת.", "אִית", "תַַּנָּיֵי", "תַּנֵּי", "נְמוּשׁוֹת.", "וְאִית", "תַּנָּיֵי", "תַּנֵּי", "מְשׁוּשׁוֹת.", "מָאן", "דְּאָמַר", "נְמוּשׁוֹת", "שֶׁהֵן", "בָּאִין", "בְּסוֹף.", "וּמָאן", "דְּאָמַר", "מְשׁוּשׁוֹת", "שֶׁהֵן", "מְמַשְׁמְשִׁין", "וּבָאִין.", "רִבִּי", "חוּנָא", "בְשֵׁם", "מְנַחֵם", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "הָיָה", "יוֹצֵא", "מִן", "הַנְּמוּשׁוֹת", "וּמֵבִיא", "פַּרְנָסָתוֹ", "שֶׁל", "כָּל", "הַשָּׁנָה."]
def paragraph3 : List String := ["תַּנִּי", "מַתְּנֹת", "עֲנִיִים", "שֶׁבַּשָּׂדֶה", "שֶׁאֵין", "עֲנִיִים", "מַקְפִּידִין", "עֲלֵיהֶן", "הֲרֶי", "הֵן", "שֶׁל", "בַּעַל", "הַבַּיִת.", "רִבִּי", "בּוּן", "בַּר", "חִיָיא", "בְּעִי", "וְיֵשׁ", "אָדָם", "קוֹרֵא", "שֵׁם", "פֵּיאָה", "לְעַצְמָן.", "תַּנִּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַאי", "לֶעָנִי", "וְלַגֵּר", "תַּעֲזוֹב", "אוֹתָם", "וְלֹא", "לָעוֹרְבִין", "וְלָעֲטַלֵפִים."]

def words : List String := paragraph2 ++ paragraph3
abbrev wordRead (p : Person) : Option Nat := if p = «abba-shaul» then some 2 else none
abbrev ownerKeeps (poorCare : Bool) := !poorCare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 4 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "לָמָּה"]) else
  if p = «abba-shaul» then decide ((words.drop 11).take 2 = ["אַבָּא", "שָׁאוּל"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 42).take 3 = ["יוֹחָנָן", "בֶּן", "נוּרִי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 80).take 3 = ["שִׁמְעוֹן", "בֶּן", "יוֹחַאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 6 = ["אַבָּא", "שָׁאוּל", "הָיָה", "קוֹרֵא", "אוֹתָן", "מְשׁוּשׁוֹת."]) ∧
    (wordRead «abba-shaul» = some 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 58).take 9 = ["שֶׁאֵין", "עֲנִיִים", "מַקְפִּידִין", "עֲלֵיהֶן", "הֲרֶי", "הֵן", "שֶׁל", "בַּעַל", "הַבַּיִת."]) ∧
    (ownerKeeps c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GleaningAfterTheGropers
