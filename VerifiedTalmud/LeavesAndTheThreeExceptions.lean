import VerifiedTalmud.Catalog
/-! 2:2:8. Rabbi Jacob transmits Rabbi Yoḥanan’s list. Passing all three exclusions requires the absence of every listed condition. The question about unspecified leaves matters precisely when classifying by the request or by the source would make a difference. Either other exclusion would settle both tests alike. -/
namespace Talmud.LeavesAndTheThreeExceptions
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "בַּכֹּל", "מִתְרַפִּין", "חוּץ", "מֵעֲבוֹדָה", "זָרָה", "וְגִילּוּי", "עֲרָיוֹת", "וּשְׁפִיכוּת", "דָּמִים.", "רִבִּי", "פִינְחָס", "בָּעֵי.", "עַד", "כְּדוֹן.", "כְּשֶׁאָמַר", "לוֹ.", "הֲבֵא", "לִי", "עָלִים", "מֵעֲבוֹדָה", "זָרָה.", "וְהֵבִיא", "לוֹ.", "אָמַר", "לוֹ.", "הֲבֵא", "לִי", "עָלִים", "סְתָם.", "וְהֵבִיא", "לוֹ", "מֵעֲבוֹדָה", "זָרָה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "רִבִּי", "אָחָה", "הֲוָה", "לֵיהּ", "צְמַרְמוֹרִין.", "אַייתוֹן", "לֵיהּ", "מִן", "זִכְרוּתֵיהּ", "דְּדוֹהִי", "וְלֹא", "אִישְׁתָּה.", "אַייתוֹן", "לְרִבִּי", "יוֹנָה", "וְאִישׁתִּי.", "אָמַר", "רִבִּי", "מָנָא.", "אִילּוּ", "הֲוָה", "רִבִּי", "יוֹנָה", "אַבָּא", "יְדַע", "מֵאָן", "הֲווֹן", "לָא", "הֲוָה", "שָׁתֵי."]

def excluded (idol relation blood : Bool) := idol || relation || blood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (i r b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 9 = ["בַּכֹּל", "מִתְרַפִּין", "חוּץ", "מֵעֲבוֹדָה", "זָרָה", "וְגִילּוּי", "עֲרָיוֹת", "וּשְׁפִיכוּת", "דָּמִים."]) ∧
    (excluded i r b = false ↔ i = false ∧ r = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> cases b <;> decide

theorem consequence (r b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 4 = ["הֲבֵא", "לִי", "עָלִים", "סְתָם."] ∧
     (words.drop 34).take 4 = ["וְהֵבִיא", "לוֹ", "מֵעֲבוֹדָה", "זָרָה."]) ∧
    (excluded false r b ≠ excluded true r b ↔ r = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.LeavesAndTheThreeExceptions
