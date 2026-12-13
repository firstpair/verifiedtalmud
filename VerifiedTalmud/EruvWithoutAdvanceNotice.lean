import VerifiedTalmud.Catalog
/-! 7:10:4. In the case Rabbi Ḥama bar Ḥanina reports, Rabbi Ḥiyya invokes available grounds for leniency. With consent absent, the objection remains in this model only when no such ground is available. On this reading a departure from the initial consent test requires both an objection and an available leniency. The argument alone does not decide every case of absent consent. -/
namespace Talmud.EruvWithoutAdvanceNotice
open Catalog

def words : List String := ["רִבִּי", "בָּא", "בְרֵיהּ", "דְּרִבִּי", "פַּפַּי", "בְשֵׁם", "רִבִּי", "חָמָא", "בַּר", "חֲנֵינָה.", "מַעֲשֶׂה", "בִאִשָׁה", "אַחַת", "שֶׁעֵירְבָה", "לַחֲמוּתָהּ", "בְּלֹא", "דַעְתָּהּ.", "וְאֲתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יִשְׁמָעֵאל", "וּבִיקֵּשׁ", "לֶאֱסוֹר.", "אָמַר", "לֵיהּ", "רִבִּי", "חִיָיה.", "כָּך", "שָׁמַעְתִּי", "מֵאָבִיךָ.", "כָּל", "מָה", "שֶׁאַתּ", "יָכוּל", "לְהָקֶל", "בְּעֵירוּבִין", "הָקֵל."]

def disallow (missingConsent possibleLeniency : Bool) := missingConsent && !possibleLeniency

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 6).take 4 = ["רִבִּי", "חָמָא", "בַּר", "חֲנֵינָה."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 26).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 7 = ["מַעֲשֶׂה", "בִאִשָׁה", "אַחַת", "שֶׁעֵירְבָה", "לַחֲמוּתָהּ", "בְּלֹא", "דַעְתָּהּ."] ∧
     (words.drop 22).take 2 = ["וּבִיקֵּשׁ", "לֶאֱסוֹר."] ∧
     (words.drop 31).take 7 = ["כָּל", "מָה", "שֶׁאַתּ", "יָכוּל", "לְהָקֶל", "בְּעֵירוּבִין", "הָקֵל."]) ∧
    (disallow true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (missing l : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 28).take 10 = ["כָּך", "שָׁמַעְתִּי", "מֵאָבִיךָ.", "כָּל", "מָה", "שֶׁאַתּ", "יָכוּל", "לְהָקֶל", "בְּעֵירוּבִין", "הָקֵל."]) ∧
    (disallow missing l ≠ missing ↔ missing = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases missing <;> cases l <;> decide

end Talmud.EruvWithoutAdvanceNotice
