import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:3:4. Rabbi Yishmael ben Yose joins a purity vote based on Pinḥas ben Yair’s testimony, then withdraws from a vote on tithe exemption.
MODEL: Separate support for purity from willingness to approve exemption. Withdrawing is not a vote against exemption. Test a proposed automatic transfer.
-/
namespace Talmud.AscalonVoteTransfer
open Catalog

def test (v : Person) (witness : Person) (pure supportsExemption automatic : Prop) := v=«rabbi-yishmael-b-yose» ∧ witness=«rabbi-pinchas-b-yair» ∧ pure ∧ (automatic → (pure → supportsExemption))

def attribution4 : List String := ["אַשְׁכָּחַת", "אָמַר.", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵה", "חָלוּק", "עַל", "ר׳", "אבון.", "דְּאָמַר", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "חִילְפַיי.", "רִבִּי", "וְרִבִּי", "יִשְׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי", "וּבַר", "הַקַּפָּר", "נִמְנוּ", "עַל", "[אֲוֵיר]", "אַשְׁקְלוֹן", "וְטִיהֲרוּהוּ", "מִפִּי", "רִבִּי", "פִּינְחָס", "בֶּן", "יָאִיר", "שֶׁאָמַר.", "יוֹרְדִּין", "הָיִינוּ", "לְסִירְקִי", "שֶׁלְּאַשְׁקְלוֹן", "וְלוֹקְחִין", "חִטִּים", "וְעוֹלִין", "לְעִירֵינוּ", "וְטוֹבְלִין", "וְאוֹכְלִים", "בִּתְרוּמָתֵינוּ.", "לְמָחָר", "בִּיקְּשׁוּ", "לְהִימָּנוֹת", "עָלֶיהָ", "לְפוֹטְרוֹ", "מִן", "הַמַּעְשְׂרוֹת", "וּמָשַׁךְ", "רִבִּי", "יִשְּׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי", "אֶת", "יָדָיו.", "שֶׁהָיָה", "מִסְתַּמֵּךְ", "עַל", "בֶּן", "הַקַּפָּר.", "אָמַר", "לוֹ.", "בְּנִי.", "לָמָּה", "לֹא", "אָמַרְתָּ", "[לִי].", "לֹא", "מָשַׁכְתָּ", "אֶת", "יָדֶיךָ.", "וְהָיִיתִי", "אוֹמֵר", "לָךְ.", "אֶתְמוֹל", "אֲנִי", "טִימֵּאתִי", "וַאֲנִי", "טִיהָרְתִּי.", "עַכְשָׁיו", "אֲנִי", "אוֹמֵר", "לָךְ.", "שֶׁמָּא", "שֶׁנִּתְכַּבְּשָׁה", "מִדְּבַר", "תּוֹרָה", "הֵיאַךְ", "אֲנִי", "פוֹטְרָהּ", "מִדְּבַר", "תּוֹרָה.", "מֵאֵימָתַי", "הִיא", "טְמֵאָה", "מִשּׁוּם", "אֶרֶץ", "הָעַמִּים.", "אַשְׁכַּח", "תַּנֵּי", "בְשֵׁם", "אַבָּיֵי.", "מֵאֵילֵיהֶן", "קִיבְּלוּ", "עֲלֵיהֶן", "אֶת", "הַמַּעְשְׂרוֹת.", "וְאָמַר.", "יְאוּת", "מַעְשְׂרוֹת", "מִדִּבְרֵיהֶן", "וּמָזוֹן", "הַבָּנוֹת", "מִדִּבְרֵיהֶן", "וְדִבְרֵיהֶן", "עוֹקְרִין", "אֶת", "דִּבְרֵיהֶן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((attribution4.drop 11).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rebbi-hilfai» then decide ((attribution4.drop 13).take 2 = ["בְּשֵׁם", "חִילְפַיי."]) else
  if p = «rabi» then decide ((attribution4.drop 15).take 3 = ["רִבִּי", "וְרִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «bar-kappara» then decide ((attribution4.drop 21).take 2 = ["וּבַר", "הַקַּפָּר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution4.drop 105).take 2 = ["בְשֵׁם", "אַבָּיֵי."]) else
  false

theorem criterion (p a : Prop) :
    (participant «rabbi-simon» = true ∧
     participant «rebbi-hilfai» = true ∧
     participant «rabi» = true ∧
     participant «bar-kappara» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (test «rabbi-yishmael-b-yose» «rabbi-pinchas-b-yair» p False a ↔ p ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-pinchas-b-yair»] at * <;> grind

theorem boundary (p : Prop) :
    (participant «rabbi-simon» = true ∧
     participant «rebbi-hilfai» = true ∧
     participant «rabi» = true ∧
     participant «bar-kappara» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (test «rabbi-yishmael-b-yose» «rabbi-pinchas-b-yair» p True False ∧ test «rabbi-yishmael-b-yose» «rabbi-pinchas-b-yair» p False False ↔ p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-pinchas-b-yair»] at * <;> grind

end Talmud.AscalonVoteTransfer
