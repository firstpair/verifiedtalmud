import VerifiedTalmud.Catalog
/-! 2:1:10. Distinguish swallowing and dipping food from spitting out and anointing. The passage classifies uses of tithe goods. Oil stands opposite wine or vinegar in both clauses. The rule concerns permissible use alone. -/
namespace Talmud.OrdinaryUseAndDiscardedLiquids
open Catalog

def words : List String := ["כֵּיצַד", "לוֹכַל", "דָּבָר", "שֶׁדַּרְכּוֹ", "לוֹכַל.", "אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לֹא", "פַת", "שֶׁעִיפִּישָׁה", "וְלֹא", "קְנוּבַת", "יָרָק", "וְלֹא", "תַבְשִׁיל", "שֶׁעִיבְּרָה", "צוּרָתוֹ.", "וְכֵן", "הוּא", "אִם", "בִּיקֵּשׁ", "לוֹכַל", "תַּרְדִּין", "חַיִין", "אוֹ", "לָכוּס", "חִיטִּין", "חַיוֹת", "אֵין", "שׁוֹמְעִין", "לֹו.", "כֵּיצַד", "לִשְׁתּוֹת", "דָּבָר", "שֶׁדַּרְכּוֹ", "לִשְׁתּוֹת.", "אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לִשְׁתּוֹת", "לֹא", "אֱנַיֹגָרוֹן", "וְלֹא", "אֵכְסֻיגָרוֹן", "וְלֹא", "יַיִן", "בִּשְׁמָרִין.", "הַחוֹשֵׁשׁ", "בְּשִׁינָּיו", "לֹא", "יְהֵא", "מְגַמֵּא", "חוֹמֶץ", "וּפוֹלֵט", "אֲבָל", "מְגַמֵּא", "בָּהֶן", "וּבוֹלֵעַ", "וּמְטַבֵּל", "כָּל", "צוֹרְכּוֹ", "וְאֵינוֹ", "נִמְנַע.", "הַחוֹשֵׁשׁ", "בִּגְרוֹנוֹ", "לֹא", "יְעַרְעֲרֶנּוּ", "בְשֶׁמֶן", "אֲבָל", "נוֹתֵן", "הוּא", "שֶׁמֶן", "הַרְבֶּה", "לְתוֹךְ", "אֱנַיֹגָרוֹן", "וְגוֹמֵעַ.", "לֹא", "יִסּוֹךְ", "יַיִן", "וְחוֹמֶץ", "אֲבָל", "סָךְ", "הוּא", "אֶת", "הַשֶּׁמֶן.", "הַחוֹשֵׁשׁ", "אֶת", "רֹאשׁוֹ", "אוֹ", "שֶׁעָלוּ", "בוֹ", "חַטָּטִין", "סָךְ", "שֶׁמֶן", "וְלֹא", "יִסּוֹךְ", "יַיִן", "וְחוֹמֶץ."]

inductive Use1100 where
  | discard | swallow | dip | rub
  deriving DecidableEq
open Use1100
def vinegar1100 : Use1100 → Bool
  | swallow | dip => true
  | _ => false
def rubbing1100 (oil discomfort : Bool) := if discomfort then oil else if oil then true else false

theorem textualCase (u : Use1100) :
    ((words.drop 48).take 16 = ["הַחוֹשֵׁשׁ", "בְּשִׁינָּיו", "לֹא", "יְהֵא", "מְגַמֵּא", "חוֹמֶץ", "וּפוֹלֵט", "אֲבָל", "מְגַמֵּא", "בָּהֶן", "וּבוֹלֵעַ", "וּמְטַבֵּל", "כָּל", "צוֹרְכּוֹ", "וְאֵינוֹ", "נִמְנַע."] ∧
     (words.drop 77).take 9 = ["לֹא", "יִסּוֹךְ", "יַיִן", "וְחוֹמֶץ", "אֲבָל", "סָךְ", "הוּא", "אֶת", "הַשֶּׁמֶן."]) ∧
    (vinegar1100 u = true ↔ u = swallow ∨ u = dip) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (o d : Bool) :
    ((words.drop 77).take 22 = ["לֹא", "יִסּוֹךְ", "יַיִן", "וְחוֹמֶץ", "אֲבָל", "סָךְ", "הוּא", "אֶת", "הַשֶּׁמֶן.", "הַחוֹשֵׁשׁ", "אֶת", "רֹאשׁוֹ", "אוֹ", "שֶׁעָלוּ", "בוֹ", "חַטָּטִין", "סָךְ", "שֶׁמֶן", "וְלֹא", "יִסּוֹךְ", "יַיִן", "וְחוֹמֶץ."]) ∧
    (rubbing1100 o d = o ∧ rubbing1100 o true = rubbing1100 o false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

end Talmud.OrdinaryUseAndDiscardedLiquids
