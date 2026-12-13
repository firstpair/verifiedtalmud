import VerifiedTalmud.Catalog
/-! 9:1:25. The complete seven-word local blessing occurs twice. The national wording and closing prayer differ. The supplied name Shimon follows the bracketed reading. The blessing at the new site appears strictly between the two descriptions of what to say at a place of removal. -/
namespace Talmud.LocalRemovalFormula
open Catalog

def words : List String := ["מָקוֹם", "שֶׁנֶּעֶקְרָה", "מִמֶּנּוּ", "עֲבוֹדָה", "זָרָה", "אוֹמֵר", "בָּרוּךְ", "שֶׁעָקַר", "עֲבוֹדָה", "זָרָה", "מֵאַרְצֵינוּ", "כו׳.", "מַתְנִיתָא", "כְּשֶׁנֶּעֶקְרָה", "מִכָּל", "מְקוֹמוֹת", "אֶרֶץ", "יִשְׂרָאֵל", "אֲבָל", "אִם", "נֶעֶקְרָה", "מִמָּקוֹם", "אֶחָד", "אוֹמֵר", "בָּרוּךְ", "שֶׁעָקַר", "עֲבוֹדָה", "זָרָה", "מִן", "הַמָּקוֹם", "הַזֶּה.", "נֶעֶקְרָה", "מִמָּקוֹם", "אֶחָד", "וְנִקְבְּעָה", "בְּמָקוֹם", "אַחֵר.", "מָקוֹם", "שֶׁנִּיתְּנָה", "בוֹ", "אוֹמֵר", "בָּרוּךְ", "אֶרֶךְ", "אַפַּיִם.", "וּמָקוֹם", "שֶׁנֶּעֶקְרָה", "מִמֶּנּוּ", "אוֹמֵר", "בָּרוּךְ", "שֶׁעָקַר", "עֲבוֹדָה", "זָרָה", "מִן", "הַמָּקוֹם", "הַזֶּה.", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהֵינוּ", "וֵאלֹהֵי", "אֲבוֹתֵינוּ", "כְּשֵׁם", "שֶׁעָקַרְתָּה", "אוֹתָהּ", "מִן", "הַמָּקוֹם", "הַזֶּה", "כַּךְ", "תַּעֲקוֹר", "אוֹתָהּ", "מִן", "הַמְּקוֹמוֹת", "כוּלָּם", "וְתַחֲזִיר", "לֵב", "עוֹבְדֶיהָ", "לְעוֹבְדֶּךָ.", "וְלֹא", "נִמְצָא", "מִתְפַּלֵּל", "עַל", "עוֹבְדֵי", "עֲבוֹדָה", "זָרָה.", "תַּנִּי", "רִבִּי", "[שִׁמְעוֹן]", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "אַף", "בְּחוּצָה", "לָאָרֶץ", "צָרִיךְ", "לוֹמַר", "כֵּן."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 24).take 7).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 86).take 4 = ["רִבִּי", "[שִׁמְעוֹן]", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 13).take 5 = ["כְּשֶׁנֶּעֶקְרָה", "מִכָּל", "מְקוֹמוֹת", "אֶרֶץ", "יִשְׂרָאֵל"] ∧
     (words.drop 19).take 4 = ["אִם", "נֶעֶקְרָה", "מִמָּקוֹם", "אֶחָד"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 34).take 3 = ["וְנִקְבְּעָה", "בְּמָקוֹם", "אַחֵר."] ∧
     (words.drop 41).take 3 = ["בָּרוּךְ", "אֶרֶךְ", "אַפַּיִם."] ∧
     (words.drop 44).take 3 = ["וּמָקוֹם", "שֶׁנֶּעֶקְרָה", "מִמֶּנּוּ"]) ∧
    (hits.headD 0 + formula.length ≤ 41 ∧ 41 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LocalRemovalFormula
