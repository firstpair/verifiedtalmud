import VerifiedTalmud.Catalog
/-! 2:5:3. Distinguish hook fishing and a stationary net from the suspended trade. Take Rabbi Immi’s objection as reporting diminished enjoyment even with both options. -/
namespace Talmud.AlternativeFishingAndFestivalJoy
open Catalog

def words : List String := ["קִיבְּלוּ", "עֲלֵיהֶן", "חַרְמֵי", "טִיבֵּרִיָּה", "וּדְשׁוּשֵׁי", "עַכּוֹ", "וּגְרוֹסֵי", "צִיפּוֹרִין", "שֶׁלֹּא", "לַעֲשׂוֹת", "מְלָאכָה", "בְחוֹלוֹ", "שֶׁלְמוֹעֵד.", "נִיחָא", "גְּרוֹסֵי", "צִיפּוֹרִין", "דְּשׁוּשֵׁי", "עַכּוֹ.", "חַרְמֵי", "טִיבֵּרִיָּה", "וְאֵינָן", "מְמָעֲטִין", "בְּשִׂמְחַת", "הָרֶגֶל.", "צָד", "הוּא", "בְחָכָּה", "צָד", "הוּא", "בְמִכְמוֹרֶת.", "אֲפִילוּ", "כֵן", "אֵינָן", "מְמָעֲטִין", "בְּשִׂמְחַת", "הָרֶגֶל.", "רִבִּי", "אִימִּי", "מֵיקַל", "לוֹן", "שֶׁהֵן", "מְמָעֲטִין", "בְּשִׂמְחַת", "הָרֶגֶל."]

abbrev alternatives (hook stationary : Bool) := hook || stationary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 36).take 2 = ["רִבִּי", "אִימִּי"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 18).take 6 = ["חַרְמֵי", "טִיבֵּרִיָּה", "וְאֵינָן", "מְמָעֲטִין", "בְּשִׂמְחַת", "הָרֶגֶל."] ∧
     (words.drop 24).take 6 = ["צָד", "הוּא", "בְחָכָּה", "צָד", "הוּא", "בְמִכְמוֹרֶת."]) ∧
    (alternatives h s = false ↔ h = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 30).take 6 = ["אֲפִילוּ", "כֵן", "אֵינָן", "מְמָעֲטִין", "בְּשִׂמְחַת", "הָרֶגֶל."] ∧
     (words.drop 36).take 8 = ["רִבִּי", "אִימִּי", "מֵיקַל", "לוֹן", "שֶׁהֵן", "מְמָעֲטִין", "בְּשִׂמְחַת", "הָרֶגֶל."]) ∧
    (¬ (alternatives true true = true → true = false)) := by
  refine ⟨by decide, ?_⟩
  simp [alternatives]

end Talmud.AlternativeFishingAndFestivalJoy
