import VerifiedTalmud.Catalog
/-! 1:1:20. The flags mark a mention by habit of language and an explicit naming. Rav Ḥisda: the deaf-mute is named only by formula and is not meant. The flags mark listing the deaf-mute among the first five and among the last five. Rebbi Yose bi Rebbi Bun: he is listed in neither, so the Mishnah follows the Tanna Rabbi Yose (b. Ḥalafta). The Amora Rebbi Yose who first speaks is taken to be Rabbi Yose b. Zevida by the project’s convention. -/
namespace Talmud.RavHisdaDeafMuteIsAFormula
open Catalog

def words : List String := ["אָמַר", "רַב", "חִסְדָּא", "לֵית", "כַּאן", "חֵרֵשׁ.", "אַשְׁגָּרַת", "לָשׁוֹן.", "הֵי", "מַתְנִיתָא.", "אָמַר", "רִבִּי", "יוֹסֵי", "מִסְתַּבְּרָא", "יוֹדֵי", "רַב", "חִסְדָּא", "בִּתְרוּמוֹת", "דְּהִיא", "דְרִבִּי", "יוֹסֵי.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "עַל", "כּוֹרְחָךְ", "אִיתְמַר", "דְּהִיא", "דְרִבִּי", "יוֹסֵי", "דְתַנִּינָן", "חֲמִישְׁתֵּי", "קַדְמִיָּתָא", "וְלֹא", "תַנִּינָתָהּ", "עִמְּהוֹן.", "וְאִין", "מִשּׁוּם", "שֶׁאֵין", "תְּרוּמָתוֹ", "תְרוּמָה.", "וְהָתַנִּינָן", "חֲמִישְׁתֵּי", "אַחֲרָיָיתָא", "וְלֹא", "תַנִּינָתָהּ", "עִמְּהוֹן.", "הֲרֵי", "סוֹפָךְ", "מֵימַר", "דְּרִבִּי", "יוֹסֵי", "הִיא."]

abbrev deafMuteMeant (formula named : Bool) := named && !formula
abbrev rabbiYosesMishnah (inFirstFive inLastFive : Bool) := !inFirstFive && !inLastFive

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רַב", "חִסְדָּא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 11).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 22).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 31).take 2 = ["דְרִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 4 = ["לֵית", "כַּאן", "חֵרֵשׁ.", "אַשְׁגָּרַת"]) ∧
    (deafMuteMeant true n = false ∧ deafMuteMeant false true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f l : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 5 = ["דְתַנִּינָן", "חֲמִישְׁתֵּי", "קַדְמִיָּתָא", "וְלֹא", "תַנִּינָתָהּ"]) ∧
    (rabbiYosesMishnah false false = true ∧ rabbiYosesMishnah true l = false ∧ rabbiYosesMishnah f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.RavHisdaDeafMuteIsAFormula
