import VerifiedTalmud.Catalog
/-! 1:5:5. There (Mishnah Sanhedrin 6:3) he said a man is covered in front and a woman in front and behind; Rebbi Yudan here is the Tanna Rabbi Yehuda bar Ilai, whose name the Jerusalem Talmud writes Yudan (an identification from the Mishnah). the first flag marks a woman, the second one who is being executed. A man has one side covered. There she is ready for death; here she may be found pure and young priests might be aroused by her, so the reason differs. The flag marks a woman not being executed. -/
namespace Talmud.RebbiYudansSwitchedPositions
open Catalog

def words : List String := ["מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָן.", "תַּמָּן", "הוּא", "אָמַר.", "הָאִישׁ", "מְכַסִּין", "אוֹתוֹ", "מִלְּפָנָיו.", "וְהָאִשָּׁה", "מִלְּפָנֶיהָ", "וּמִלְּאַחֲרֶיהָ.", "וְהָכָא", "הוּא", "אָמַר", "הָכֵין.", "תַּמָּן", "מִכָּל", "מָקוֹם", "לְמִיתָה", "הִיא", "מְתוּקֶּנֶת.", "בְּרַם", "הָכָא", "שֶׁמָּא", "תִימָּצֵא", "טְהוֹרָה", "וְיִתְגָּרוּ", "בָהּ", "פִּירְחֵי", "כְהוּנָּה.", "מִחְלְפָה", "שִׁיטַּתְהוֹן", "דְּרַבָּנִן.", "תַּמָּן", "אִינּוּן", "אָמְרִין.", "הָאִישׁ", "נִסְקַל", "עָרוּם", "וְאֵין", "הָאִשָּׁה", "נִסְקֶלֶת", "עֲרוּמָה.", "וְהָכָא", "אִינּוּן", "אָמְרִין", "הָכֵין.", "תַּמָּן", "וְאָהַבְתָּ", "לְרֶעֲךְ", "כָמוֹךָ.", "יָבוֹר", "לוֹ", "מִיתָה", "קַלָה", "שֶׁבְּקַלּוֹת.", "בְּרַם", "הָכָא", "וְנִיוַּסְּרוּ", "כָּל", "הַנָּשִׁים", "וְלֹא", "תַעֲשֶׂינָה", "כְּזִימַּתְכֶינָה."]

abbrev coveredSides (woman executed : Bool) : Nat := if woman && executed then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["דְּרִבִּי", "יוּדָן."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["הָאִישׁ", "מְכַסִּין", "אוֹתוֹ", "מִלְּפָנָיו."]) ∧
    (coveredSides false e = 1 ∧ coveredSides true true = 2) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 3 = ["שֶׁמָּא", "תִימָּצֵא", "טְהוֹרָה"]) ∧
    (coveredSides w false = 1) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RebbiYudansSwitchedPositions
