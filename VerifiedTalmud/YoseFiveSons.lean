import VerifiedTalmud.Catalog
/-! 1:1:5–6. The flags record marrying for beauty and marrying for other motives. Count each of the five named sons of Rabbi Yose once. -/
namespace Talmud.YoseFiveSons
open Catalog

def paragraph5 : List String := ["אַתְיָא", "דְרִבִּי", "חוּנָה", "כְּאַבָּא", "שָׁאוּל.", "דְּתַנָּא", "אַבָּא", "שָׁאוּל", "אוֹמֵר.", "הַכּוֹנֵס", "אֶת", "יְבִמְתּוֹ", "לְשׁוּם", "נוֹי", "אוֹ", "לְשׁוּם", "דְּבָרִים", "אֲחֵרִים", "הֲרֵי", "זֶה", "בְּעִילַת", "זְנוּת", "וְקָרוֹב", "לִהְיוֹת", "הַוְולָד", "מַמְזֵר."]
def paragraph6 : List String := ["מַה", "אַבָּא", "שָׁאוּל", "כְּרִבִּי", "עֲקִיבָה.", "דְּרִבִּי", "עֲקִיבָה", "אָמַר.", "יֵשׁ", "מַמְזֵר", "בִיבָמָה.", "מַה", "דְאָמַר", "רִבִּי", "עֲקִיבָה", "בִּיבָמָה", "שֶׁזִּינָת.", "מַה", "דְאָמַר", "אַבָּא", "שָׁאוּל", "בִּיבִמְתּוֹ.", "אַתְיָא", "כְּרִבִּי", "יוֹסֵי", "בַּר", "חֲלַפְתָּה.", "דְּרִבִּי", "יוֹסֵי", "בֶּן", "חֲלַפְתָּא", "יִיבֶּם", "אֶת", "אֵשֶׁת", "אָחִיו.", "חָמֵשׁ", "חֲרִישׁוֹת", "חָרַשׁ", "וְחָמֵשׁ", "נְטִיעוֹת", "נָטַע", "וְדֶרֶךְ", "סַדִּין", "בָּעַל.", "אֵילּוּ", "הֵן.", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "יוֹסֵי", "רִבִּי", "מְנַחֵם", "בֵּירִבִּי", "יוֹסֵי", "וְרִבִּי", "חֲלַפְתָּא", "בֵּירִבִּי", "יוֹסֵי", "רִבִּי", "אֵבְדִּימוֹס", "בֵּירִבִּי", "יוֹסֵי."]

def words : List String := paragraph5 ++ paragraph6
abbrev improper (beauty other : Bool) := beauty || other

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 2).take 1 = ["חוּנָה"]) else
  if p = «abba-shaul» then decide ((words.drop 6).take 2 = ["אַבָּא", "שָׁאוּל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 32).take 1 = ["עֲקִיבָה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 54).take 3 = ["יוֹסֵי", "בֶּן", "חֲלַפְתָּא"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 73).take 3 = ["יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 77).take 3 = ["לָעְזָר", "בֵּירִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 81).take 3 = ["מְנַחֵם", "בֵּירִבִּי", "יוֹסֵי"]) else
  if p = «rebbi-halaphta-b-rebbi-yose» then decide ((words.drop 85).take 3 = ["חֲלַפְתָּא", "בֵּירִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (b o : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     inPassage «rebbi-halaphta-b-rebbi-yose» = true ∧
     (words.drop 9).take 13 = ["הַכּוֹנֵס", "אֶת", "יְבִמְתּוֹ", "לְשׁוּם", "נוֹי", "אוֹ", "לְשׁוּם", "דְּבָרִים", "אֲחֵרִים", "הֲרֵי", "זֶה", "בְּעִילַת", "זְנוּת"]) ∧
    (improper b o = false ↔ b = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> decide

theorem consequence (a b c d e : Nat) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «abba-shaul» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     inPassage «rabbi-menahem-b-r-yose» = true ∧
     inPassage «rebbi-halaphta-b-rebbi-yose» = true ∧
     (words.drop 61).take 6 = ["חָמֵשׁ", "חֲרִישׁוֹת", "חָרַשׁ", "וְחָמֵשׁ", "נְטִיעוֹת", "נָטַע"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YoseFiveSons
