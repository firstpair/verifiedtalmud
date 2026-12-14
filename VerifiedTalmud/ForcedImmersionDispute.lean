import VerifiedTalmud.Catalog
/-! 2:5:7. The first flag separates her husband from pure foods. The second selects the view Rabbi Shammai reports from Rav. Rabbi Lazar reports in Rabbi Ḥanina’s name that an immersion needs intent. Rabbi Naḥman and Rabbi Mana at the end are not modeled. -/
namespace Talmud.ForcedImmersionDispute
open Catalog

def words : List String := ["נִידָּה", "שֶׁנֶּאֶנְסָה", "וְטָבְלָה.", "רִבִּי", "שַׁמַּי", "בְשֵׁם", "רַב.", "טְהוֹרָה", "לְבֵיתָהּ", "וּטְמֵיאָה", "לְטַהֲרוֹת.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "טְמֵיאָה", "בֵין", "לְבֵיתָהּ", "בֵּין", "לְטַהֲרוֹת.", "מַה", "טַעֲם.", "וְכוּבַּס", "שֵׁנִית", "וְטָהֵר.", "מַה", "הָרִאשׁוֹנָה", "לַדַּעַת", "אַף", "הַשְּׁנִיָיה", "לַדַּעַת.", "מְנַיִין", "שֶׁהָרִאשׁוֹנָה", "לַדַּעַת.", "וְצִוָּה", "הַכֹּהֵן", "וְכִבְּסוּ.", "לַדַּעַת.", "וַאֲנָן", "חַמְיי", "רַבָּנִן", "מְקַדְּמִין", "לְעִיבּוּרָה.", "רִבִּי", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "מָנָא.", "מִצְוָה", "לְהַקְדִּים", "כְּדֵי", "לְזָרֵז", "בַּמִּצְוֹת."]

abbrev pure (forHusband ravView : Bool) := forHusband && ravView

def inPassage (p : Person) : Bool :=
  if p = «rebbi-shammai» then decide ((words.drop 4).take 1 = ["שַׁמַּי"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 1 = ["לָעְזָר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 15).take 1 = ["חֲנִינָה."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rebbi-shammai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 7).take 4 = ["טְהוֹרָה", "לְבֵיתָהּ", "וּטְמֵיאָה", "לְטַהֲרוֹת."]) ∧
    (pure h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rebbi-shammai» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 16).take 5 = ["טְמֵיאָה", "בֵין", "לְבֵיתָהּ", "בֵּין", "לְטַהֲרוֹת."]) ∧
    (pure h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ForcedImmersionDispute
