import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2:1:4. The flags record a fit priest and a service vessel. Rabbi Shimon derives a different rule from the verse. Combining the two is a hypothetical, not a position stated here. -/
namespace Talmud.KindlingRequirements
open Catalog

def words : List String := ["תַּנֵּי.", "אָמַר", "רִבִּי", "יְהוּדָה.", "מְנַיִין", "לְהַצָּתַת", "הָאֲלִיתָא", "שֶׁלֹּא", "תְהֵא", "אֶלָּא", "בְכֹהֵן", "כָּשֵׁר", "וּבִכְלִי", "שָׁרֵת.", "תַּלְמוּד", "לוֹמַר", "וְנָתְנוּ", "בְּנֵי", "אַהֲרֹן", "הַכֹּהֵן", "אֵשׁ", "עַל", "הַמִּזְבֵּחַ.", "אָמַר", "רִבִּי", "שִׁמְעוֹן.", "וְכִי", "עָלָת", "עַל", "לֵב", "שֶׁהַזָּר", "קָרֵב", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "וְנָתְנוּ", "בְּנֵי", "אַהֲרֹן", "הַכֹּהֵן", "אֵשׁ", "עַל", "הַמִּזְבֵּחַ.", "לִימֵּד", "עַל", "הַצָּתַת", "הָאֵשׁ", "שֶׁלֹּא", "תְהֵא", "אֶלָּא", "בְרֹאשׁוֹ", "שֶׁלְמִזְבֵּחַ.", "הָתִיבוּן.", "וָהָא", "כְתִיב", "וְהָאֵשׁ", "עַל", "הַמִּזְבֵּחַ", "תּוּקַד", "בּוֹ", "לֹא", "תִכְבֶּה.", "מִיכָּן", "לְהַצָּתַת", "הָאֵשׁ", "שֶׁלֹּא", "תְהֵא", "אֶלָּא", "בְרֹאשׁוֹ", "שֶׁלְמִזְבֵּחַ.", "דִּבְרֵי", "רִבִּי", "יְהוּדָה.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יְהוּדָה.", "תַּמָּן", "הִיא", "צְרִיכָה", "כֹהֵן", "כָּשֵׁר.", "וְכָא", "הוּא", "אֵינָהּ", "צְרִיכָה", "כֹהֵן", "כָּשֵׁר.", "אָמַר", "רִבִּי", "תַנְחוּם", "בַּר", "יוּדָן.", "מָה", "אַתְּ", "שְׁמַע", "מִינָּהּ.", "נֹאמַר", "בְּרֹאשׁ", "הַמִּזְבֵּחַ", "וְזָר."]

abbrev fitKindling (priest vessel : Bool) := priest && vessel
abbrev atTop (top : Bool) := top

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יְהוּדָה."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 1 = ["שִׁמְעוֹן."]) else
  false


def participant (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 16).take 8 = ["וְנָתְנוּ", "בְּנֵי", "אַהֲרֹן", "הַכֹּהֵן", "אֵשׁ", "עַל", "הַמִּזְבֵּחַ.", "אָמַר"]) else
  if p = «rebbi-tanhum-b-yudan» then decide ((words.drop 92).take 4 = ["רִבִּי", "תַנְחוּם", "בַּר", "יוּדָן."]) else
  false

theorem textualCase (p v : Bool) :
    (participant «aaron» = true ∧
     participant «rebbi-tanhum-b-yudan» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 7 = ["שֶׁלֹּא", "תְהֵא", "אֶלָּא", "בְכֹהֵן", "כָּשֵׁר", "וּבִכְלִי", "שָׁרֵת."]) ∧
    (fitKindling p v = true ↔ p = true ∧ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> decide

theorem consequence (p v t : Bool) :
    (participant «aaron» = true ∧
     participant «rebbi-tanhum-b-yudan» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 50).take 5 = ["שֶׁלֹּא", "תְהֵא", "אֶלָּא", "בְרֹאשׁוֹ", "שֶׁלְמִזְבֵּחַ."]) ∧
    ((fitKindling p v && atTop t) = true ↔ p = true ∧ v = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> cases t <;> decide

end Talmud.KindlingRequirements
