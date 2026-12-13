import VerifiedTalmud.Catalog
/-! 1:4:8. The report in Rav’s name and Rabbi Ḥiyya’s teaching disagree about pulling goods in a courtyard belonging to neither party. Assuming a separate effective lifting would suffice, only pulling without lifting separates the tests. In the neutral courtyard, with a completed pull and no independent lifting, the result alone identifies which of the two readings is in use. -/
namespace Talmud.AcquisitionInANeutralCourtyard
open Catalog

def words : List String := ["רִבִּי", "שְׁמוּאֵל", "וְרִבִּי", "זְעִירָא", "רִבִּי", "חִיָיה", "בַר", "אַשִּׁי", "בְשֵׁם", "רַב.", "אֵין", "מְשִׁיכָה", "קוֹנָה", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן.", "תַּנֵּי", "רִבִּי", "חִיָיה", "וּפְלִיג.", "אֵימָתִי", "אָמְרוּ.", "הַמְטַלְטְלִין", "נִיקְנִין", "בִּמְשִׁיכָה.", "בִּרְשׁוּת", "הָרַבִּים", "אוֹ", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן.", "אֲבָל", "בִּרְשׁוּת", "הַלּוֹקֵחַ", "כֵּיוָן", "שֶׁקִּיבֵּל", "עָלָיו", "זָכָה.", "בִּרְשׁוּת", "הַמּוֹכֵר", "לֹא", "קָנָה", "עַד", "שָׁעָה", "שֶׁיַּגְבִּיהַּ", "אוֹ", "עַד", "שָׁעָה", "שֶׁיִּמְשׁוֹךְ", "וְיוֹצֵא", "חוּץ", "רְשׁוּת", "הַבְּעָלִים.", "בִּרְשׁוּת", "זֶה", "שֶׁהֵן", "מוּפְקָדִין", "אֶצְלוֹ", "לֹא", "קָנָה", "עַד", "שֶׁיְזַכֶּה", "הוּא", "בָהֶן", "אוֹ", "עַד", "שֶׁיַּשְׂכִּיר", "לוֹ", "אֶת", "מְקוֹמוֹ."]

def acquired (permitsPull lifted pulled : Bool) := lifted || (permitsPull && pulled)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["וְרִבִּי", "זְעִירָא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 4).take 4 = ["רִבִּי", "חִיָיה", "בַר", "אַשִּׁי"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 17).take 3 = ["רִבִּי", "חִיָיה", "וּפְלִיג."]) else
  false

theorem textualCase (l p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 6 = ["אֵין", "מְשִׁיכָה", "קוֹנָה", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן."] ∧
     (words.drop 22).take 3 = ["הַמְטַלְטְלִין", "נִיקְנִין", "בִּמְשִׁיכָה."] ∧
     (words.drop 27).take 4 = ["אוֹ", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן."]) ∧
    (acquired true l p ≠ acquired false l p ↔ p = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 6 = ["אֵין", "מְשִׁיכָה", "קוֹנָה", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן."] ∧
     (words.drop 16).take 4 = ["תַּנֵּי", "רִבִּי", "חִיָיה", "וּפְלִיג."]) ∧
    (acquired b false true = b ∧ acquired b false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AcquisitionInANeutralCourtyard
