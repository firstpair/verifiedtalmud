import VerifiedTalmud.Catalog
/-! 4:2:10. The first flag selects Rabbi Yirmeya’s view; the other view, of the Rabbi Yose of the Jerusalem Talmud, who is not linked here, denies acquisition even in his vessels. Count the Sabbatical figs and the recitation of Shema as one matter each. -/
namespace Talmud.TarfonAndTheFigs
open Catalog

def words : List String := ["וְדִכְוָותָהּ", "מֵאֵימָתַי", "אָדָם", "זָכָה", "בְפֵירוֹתָיו", "בִּשְׁבִיעִית.", "רִבִּי", "יִרְמְיָה", "סָבַר", "מֵימַר", "מִשֶּׁיִּתְּנֵם", "לְתוֹךְ", "כֵּלָיו.", "רִבִּי", "יוֹסֵי", "סָבַר", "מֵימַר", "אֲפִילוּ", "נְתָנָם", "לְתוֹךְ", "כֵּלָיו", "לֹא", "זָכָה", "בָּהֶן", "דְּהוּא", "סָבַר", "דְּאִינּוּן", "דִּידֵיהּ.", "וְלֵית", "אִינּוּן", "דִּידֵיהּ.", "כְּהָדָא", "רִבִּי", "טַרְפוֹן", "יָרַד", "לֶאֱכֹל", "קְצִיעוֹת", "מִתּוֹךְ", "שֶׁלּוֹ", "שֶׁלֹּא", "בְטוֹבָה", "כְבֵית", "שַׁמַּי.", "חֲמוּנֵיהּ", "סַנְטֵירַיָה", "וְשׁוּרוֹן", "חַבְּטוֹן", "עָלוֹי.", "כַּד", "חֲמָא", "גַרְמֵיהּ", "בְּסַכָּנָה.", "אָמַר", "לוֹן", "בְּחַיֵיכוֹן", "אָמְרִין", "גַּו", "בֵּיתֵייהּ", "דְּטַרְפוֹן", "עַתְדִּין", "לֵיהּ", "תַּכְרִיכִין.", "כַּד", "שְׁמָעוֹן", "כֵּן", "אִישְׁתַּטְחוֹן", "עַל", "אַפֵּיהוֹן", "אָמְרִין", "לֵיהּ", "רִבִּי", "שָׁרֵי", "לָן.", "אָמַר", "לוֹן", "יֵיתֵי", "עָלַי", "עַל", "כָּל", "חוֹטֵר", "וְחוֹטֵר", "דַּהֲוָה", "נְחִית", "עָלַי.", "הֲוֵינָא", "שָׁרֵי", "לְכוֹן", "עַל", "קַדְמִיָּיא.", "בְּאִילֵּין", "תַּרְתֵּין", "מִילַּיָּיא", "נְהַג", "רִבִּי", "טַרְפוֹן", "כְּבֵית", "שַׁמַּאי", "וּסְכֵין.", "בְּהָדָא", "וּבְקִרְיַת", "שְׁמַע.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "חֲנִינָה", "בֶּן", "גַּמְלִיאֵל", "כָּל", "יָמָיו", "שֶׁל", "רִבִּי", "טַרְפוֹן", "הָיָה", "מִתְעַנֶּה", "עַל", "הַדָּבָר", "הַזֶּה", "וְאוֹמֵר", "אִי", "לִי", "שֶׁנִּתְכַּבַּדְתִּי", "בְכִתְרָהּ", "שֶׁל", "תּוֹרָה."]

abbrev acquired (firstView inVessels : Bool) := firstView && inVessels

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 6).take 4 = ["רִבִּי", "יִרְמְיָה", "סָבַר", "מֵימַר"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 32).take 3 = ["רִבִּי", "טַרְפוֹן", "יָרַד"]) else
  if p = «rabbi-abahu» then decide ((words.drop 101).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 104).take 4 = ["רִבִּי", "חֲנִינָה", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (v i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 6).take 7 = ["רִבִּי", "יִרְמְיָה", "סָבַר", "מֵימַר", "מִשֶּׁיִּתְּנֵם", "לְתוֹךְ", "כֵּלָיו."]) ∧
    (acquired v i = true ↔ v = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases i <;> decide

theorem consequence (figs shema : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 89).take 8 = ["בְּאִילֵּין", "תַּרְתֵּין", "מִילַּיָּיא", "נְהַג", "רִבִּי", "טַרְפוֹן", "כְּבֵית", "שַׁמַּאי"]) ∧
    (figs = 1 → shema = 1 → figs + shema = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TarfonAndTheFigs
