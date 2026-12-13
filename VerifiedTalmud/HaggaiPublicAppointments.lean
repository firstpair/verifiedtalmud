import VerifiedTalmud.Catalog
/-! 8:6:5. In the argument to the reluctant administrators the wick precedes the care of lives. The appeal to the Torah then belongs to the following appointment scene. Both clauses follow the Torah reference in Rabbi Ḥaggai’s practice and precede the separate report about Rabbi Ḥiyya bar Abba. -/
namespace Talmud.HaggaiPublicAppointments
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "עָאַל", "לְכֻפְרָא", "בְּעָא", "מוּקְמָא", "לוֹן", "פַּרְנָסִין", "וְלָא", "קַבְּלִין", "עֲלֵיהוֹן.", "עָאַל", "וְאָמַר", "קוֹמֵיהוֹן", "בֶּן", "בָּבָי", "עַל", "הַפְּקִיעַ.", "וּמַה", "אִם", "זֶה", "שֶׁנִּתְמַנֶּה", "עַל", "הַפְּתִילָה", "זָכָה", "לְהִימָּנוֹת", "עִם", "גְּדוֹלֵי", "הַדּוֹר.", "אַתֶּם", "שֶׁאַתֶּם", "מִתְמַנִּין", "עַל", "חַיֵּי", "נְפָשׁוֹת", "לֹא", "כָּל", "שֶׁכֵּן.", "רִבִּי", "חַגַּיי", "כַּד", "הֲוָה", "מֵקִים", "פַּרְנָסִין", "הֲוָה", "מַטְעִין", "לוֹן", "אוֹרָיְתָא", "לוֹמַר", "שֶׁכָּל", "שְׂרָרָה", "שֶׁנִּיתְּנָה", "מִתּוֹרָה", "נִיתְּנָה.", "בִּי", "מְלָכִים", "יִמְלוֹכוּ.", "בִּי", "שָׂרִים", "יְשׂוּרוּ.", "רִבִּי", "חִיָיא", "בַּר", "בָּא", "מֵקִים", "אַרְכוֹנִין."]

def grounds : List Nat := [23, 33, 47, 54, 57, 65]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 38).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 60).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "בָּא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 22).take 2 = ["עַל", "הַפְּתִילָה"] ∧
     (words.drop 32).take 6 = ["עַל", "חַיֵּי", "נְפָשׁוֹת", "לֹא", "כָּל", "שֶׁכֵּן."]) ∧
    ((grounds.take 3).Pairwise (· < ·) ∧ grounds.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 54).take 3 = ["בִּי", "מְלָכִים", "יִמְלוֹכוּ."] ∧
     (words.drop 57).take 3 = ["בִּי", "שָׂרִים", "יְשׂוּרוּ."] ∧
     (words.drop 60).take 6 = ["רִבִּי", "חִיָיא", "בַּר", "בָּא", "מֵקִים", "אַרְכוֹנִין."]) ∧
    ((grounds.drop 2).Pairwise (· < ·) ∧ grounds.getLast?.getD 0 + 1 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaggaiPublicAppointments
