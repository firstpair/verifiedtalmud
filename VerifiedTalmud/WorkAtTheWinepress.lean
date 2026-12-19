import VerifiedTalmud.Catalog
/-! 4:9:1. For the non-Jewish winepress take the limiting circumstance supplied by Rabbi Yonah, that the grapes have already been trodden crosswise. Compare only harvesting and treading. For the Israelite described here, both production tasks are excluded while carrying barrels in either direction is allowed. -/
namespace Talmud.WorkAtTheWinepress
open Catalog

def words : List String := ["משנה:", "דּוֹרְכִין", "עִם", "הַנָּכְרִי", "בַּגַּת", "אֲבָל", "לֹא", "בוֹצְרִין", "עִמּוֹ.", "יִשְׂרָאֵל", "שֶׁהוּא", "עוֹשֶׂה", "בְטוּמְאָה", "לֹא", "דוֹרְכִין", "וְלֹא", "בוֹצְרִין", "עִמּוֹ.", "אֲבָל", "מוֹלִיכִין", "עִמּוֹ", "חָבִיּוֹת", "לַגַּת", "וּמְבִיאִין", "עִמּוֹ", "מִן", "הַגָּת."]

def context4s9p2 : List String := ["הלכה:", "דּוֹרְכִין", "עִם", "הַנָּכְרִי", "בַּגַּת", "כול׳.", "אָמַר", "רִבִּי", "יוֹנָה.", "הָדָא", "דְאַתְּ", "אָמַר.", "וְהוּא", "שֶׁהִילְּכוּ", "עֲלֵיהֶן", "דְּרוּכִית", "שְׁתֵי", "וָעֶרֶב.", "אֲבָל", "לֹא", "הִילְּכוּ", "עֲלֵיהֶן", "דְּרוּכִית", "שְׁתֵי", "וָעֶרֶב", "לֹא", "בְדָא.", "רִבִּי", "יוֹסֵי", "בָעֵי.", "אִם", "בְּשֶׁהִילְּכוּ", "עֲלֵיהֶן", "דְּרוּכִית", "שְׁתֵי", "וָעֶרֶב", "אֲפִילוּ", "כְמִשְׁנָה", "הָרִאשׁוֹנָה.", "דְּתַנֵּי.", "בָּרִאשׁוֹנָה", "הָיוּ", "אוֹמְרִין.", "בּוֹצְרִין", "עִם", "הַנָּכְרִי", "וְדוֹרְכִין", "עִם", "יִשְׂרָאֵל", "מִפְּנֵי", "שֶׁעוֹשֶׂה", "בְטוּמְאָה.", "וְאֵין", "דּוֹרְכִין", "עִם", "הַגּוֹי.", "חָזְרוּ", "לוֹמַר.", "אֵין", "בּוֹצְרִין", "עִם", "הַנָּכְרִי", "וְאֵין", "דּוֹרְכִין", "עִם", "יִשְׂרָאֵל", "שֶׁהוּא", "עוֹשֶׂה", "בְטוּמְאָה.", "אֲבָל", "דּוֹרְכִין", "עִם", "הַגּוֹי", "וּמְסַיְיעִין", "עִמּוֹ", "עַד", "שֶׁיִּתְעַלֵּם", "מֶעֵינֵיהֶם.", "נִתְעַלֵּם", "מֶעֵינֵיהֶם", "נַעֲשֶׂה", "יַיִן", "נֶסֶךְ."]
inductive Work where
  | harvest | tread | bring | remove
  deriving DecidableEq
def assist (impureIsraelite : Bool) : Work → Bool
  | .harvest => false
  | .tread => !impureIsraelite
  | _ => true
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((context4s9p2.drop 7).take 2 = ["רִבִּי", "יוֹנָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 1).take 8 = ["דּוֹרְכִין", "עִם", "הַנָּכְרִי", "בַּגַּת", "אֲבָל", "לֹא", "בוֹצְרִין", "עִמּוֹ."]) ∧
    (((context4s9p2.drop 12).take 6 = ["וְהוּא", "שֶׁהִילְּכוּ", "עֲלֵיהֶן", "דְּרוּכִית", "שְׁתֵי", "וָעֶרֶב."]) ∧ (assist false .tread = true ∧ assist false .harvest = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Work) :
    ((words.drop 9).take 4 = ["יִשְׂרָאֵל", "שֶׁהוּא", "עוֹשֶׂה", "בְטוּמְאָה"] ∧
     (words.drop 18).take 9 = ["אֲבָל", "מוֹלִיכִין", "עִמּוֹ", "חָבִיּוֹת", "לַגַּת", "וּמְבִיאִין", "עִמּוֹ", "מִן", "הַגָּת."]) ∧
    (assist true w = true ↔ w = .bring ∨ w = .remove) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WorkAtTheWinepress
