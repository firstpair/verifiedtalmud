import VerifiedTalmud.Catalog
/-! 2:4:5. The flags mark writing that can be wiped off and ink containing vitriol. It must be erasable ink without vitriol. The same flags. They put no vitriol in the ink, which keeps it erasable. -/
namespace Talmud.InkThatCanBeWipedOff
open Catalog

def words : List String := ["וְכָתַב.", "יָכוֹל", "בִּדְיוֹ", "וּבְסִיקְרָא", "וּבְקוֹמוֹס", "וּבְקַלְקַנְתּוֹס.", "תַּלְמוּד", "לוֹמַר", "וּמָחָה.", "אִי", "מָחָה", "יָכוֹל", "בְּמַשְׁקִין", "אוֹ", "בְמֵי", "פֵּירוֹת.", "תַּלְמוּד", "לוֹמַר", "וְכָתַב.", "הָא", "כֵיצַד.", "כְּתָב", "שֶׁהוּא", "יָכוֹל", "לְהִימָּחוֹת.", "וְאֵי", "זוֹ", "זוֹ.", "זוֹ", "[דְיוֹ]", "שֶׁאֵין", "בּוֹ", "קַלְקַנְתּוֹס.", "וְהָתַנֵּי.", "אִם", "מָחַק", "מִתּוֹךְ", "הַסֵּפֶר", "כָּשֵׁר.", "תִּיפְתָּר", "כְּהָדֵין", "תַּנָּיָיא", "דְתַנֵּי.", "אָמַר", "רִבִּי", "מֵאִיר.", "כָּל", "יָמִים", "שֶׁהָיִינוּ", "לְמֵידִין", "אֶצֶל", "רִבִּי", "יִשְׁמָעֵאל", "לֹא", "הָיִינוּ", "נוֹתְנִין", "קַלְקַנְתּוֹס", "בַּדְּיוֹ."]

abbrev validInk (erasable vitriol : Bool) : Bool := erasable && !vitriol

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 43).take 3 = ["אָמַר", "רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 50).take 4 = ["אֶצֶל", "רִבִּי", "יִשְׁמָעֵאל", "לֹא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 3 = ["כְּתָב", "שֶׁהוּא", "יָכוֹל"]) ∧
    (validInk true false = true ∧ validInk false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (e v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 53).take 4 = ["לֹא", "הָיִינוּ", "נוֹתְנִין", "קַלְקַנְתּוֹס"]) ∧
    (validInk e true = false ∧ (validInk e v = true → v = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases v <;> decide

end Talmud.InkThatCanBeWipedOff
