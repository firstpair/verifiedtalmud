import VerifiedTalmud.Catalog
/-! 8:1:4. Rabbi Avin links Rabbi Yirmeya’s question to a dispute over movables. The disagreement between Rav and Rabbi Ḥiyya becomes visible when there is actual drawing. In Rabbi Ḥiyya’s account, when there is no lifting, a drawing sufficient in a neutral courtyard still fails on the seller’s premises precisely if the object remains within. -/
namespace Talmud.DrawingInAnotherCourtyard
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בָעֵי.", "זְרָקוֹ", "לָהּ", "בְּחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן", "מָהוּ.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "צְרִיכָה", "לְרַבָּנִין.", "אָמַר", "רִבִּי", "אָבִין.", "מַחֲלוֹקֶת", "רַב", "וְרִבִּי", "חִיָיה", "רוֹבָה.", "דָּמַר", "רִבִּי", "שְׁמוּאֵל", "רִבִּי", "זְעִירָה", "רַב", "חִיָיה", "בַר", "אַשִּׁי", "בְשֵׁם", "רַב.", "אֵין", "מְשִׁיכָה", "קוֹנָה", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן.", "וְתַנֵּי", "רִבִּי", "חִיָיה", "וּפְלִיג.", "אֵימָתִי", "אָמְרוּ.", "הַמְטַלְטְלִין", "נִקְנִין", "בִּמְשִׁיכָה.", "בִּרְשׁוּת", "הָרַבִּים", "אוֹ", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן.", "אֲבָל", "בִּרְשׁוּת", "הַלּוֹקֵחַ", "כֵּיוָן", "שֶׁקִּיבֵּל", "עָלָיו", "בִּרְשׁוּת", "הַמּוֹכֵר", "זָכָה.", "לֹא", "קָנָה", "אֶלָּא", "עַד", "שָׁעָה", "שֶׁיַּגְבִּיהַּ", "אוֹ", "עַד", "שָׁעָה", "שֶׁיִּמְשׁוֹךְ", "וְיוֹצֵא", "חוּץ", "מֵרְשׁוּת", "הַבְּעָלִים.", "בִּרְשׁוּת", "זֶה", "שֶׁהָיוּ", "מוּפְקָדִין", "אֶצְלוֹ", "לֹא", "קָנָה", "עַד", "שֶׁיְּזַכּוּהוּ", "בָהֶן", "אוֹ", "עַד", "שֶׁיִּשְׂכִּיר", "לוֹ", "אֶת", "מְקוֹמוֹ."]

def byDrawing (p : Person) (draw : Bool) := decide (p = «rabbi-chiyya») && draw
def sellerDomain (lift draw exit : Bool) := lift || (draw && exit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 17).take 2 = ["רִבִּי", "אָבִין."]) else
  if p = «rav» then decide ((words.drop 33).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 21).take 3 = ["וְרִבִּי", "חִיָיה", "רוֹבָה."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 35).take 6 = ["אֵין", "מְשִׁיכָה", "קוֹנָה", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן."] ∧
     (words.drop 47).take 9 = ["הַמְטַלְטְלִין", "נִקְנִין", "בִּמְשִׁיכָה.", "בִּרְשׁוּת", "הָרַבִּים", "אוֹ", "בְחָצֵר", "שֶׁאֵינָהּ", "שֶׁלִּשְׁנֵיהֶן."]) ∧
    (byDrawing «rav» d ≠ byDrawing «rabbi-chiyya» d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d e : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 65).take 14 = ["לֹא", "קָנָה", "אֶלָּא", "עַד", "שָׁעָה", "שֶׁיַּגְבִּיהַּ", "אוֹ", "עַד", "שָׁעָה", "שֶׁיִּמְשׁוֹךְ", "וְיוֹצֵא", "חוּץ", "מֵרְשׁוּת", "הַבְּעָלִים."]) ∧
    ((byDrawing «rabbi-chiyya» d = true ∧ sellerDomain false d e = false) ↔ d = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

end Talmud.DrawingInAnotherCourtyard
