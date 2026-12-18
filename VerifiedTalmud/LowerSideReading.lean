import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:2:4. Rabbi Yehoshua ben Levi supports the lower reading in the two reports concerning the residual threshold.
MODEL: Represent only attainment of the stated minimum in the upper and lower positions. Compare the reported textual criteria, not any physical procedure.
-/
namespace Talmud.LowerSideReading
open Catalog

def test (v : Person) (r u l : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (r ∧ l ∨ ¬r ∧ u)

def attribution4 : List String := ["וּכְרוּת", "שָׁפְכָה", "כַּל", "שֶׁנִּכְרַת", "הַגִיד", "וְנִשְׁתַּיֵיר", "בָּעֲטָרָה", "אֲפִילוּ", "כְּחוּט", "כָּשֵׁר.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "בַּעֲטָרָה", "הָעֶלְיוֹנָה.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "בַּעֲטָרָה", "הַתַּחְתּוֹנָה.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "בַּעֲטָרָה", "הַתַּחְתּוֹנָה.", "תַּמָּן", "אָמְרֵי.", "הֶעָשׂוּי", "כְמַרְזֵב", "כָּשֵׁר.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כְּקוֹלֲמוֹס", "הֲרֵי", "זֶה", "כָּשֵׁר.", "כְּקוֹלֲמוֹס", "הָפוּךְ", "הֲרֵי", "זֶה", "פָסוּל.", "נִיקֵּב", "בּוֹ", "נֶקֶב.", "מִבִּפְנִים", "פָּסוּל", "מִבַּחוּץ", "כָּשֵׁר.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "יְהוּדָה.", "מִבִּפְנִים.", "מִן", "הָעֲטָרָה", "וְלִפְנִים.", "מִבַּחוּץ.", "מִן", "הָעֲטָרָה", "וְלַחוּץ.", "נִיקֵּב", "הֲרֵי", "זֶה", "פָסוּל.", "נִסְתַּם", "הֲרֵי", "זֶה", "כָּשֵׁר.", "נִיקֵּב", "הֲרֵי", "זֶה", "פָסוּל", "מִפְּנֵי", "שֶׁהוּא", "שׁוֹפֵךְ.", "נִסְתַּם", "הֲרֵי", "זֶה", "כָּשֵׁר", "מִפְּנֵי", "שֶׁהוּא", "מוֹלִיד.", "וְזֶהוּ", "פְסוּל", "הַחוֹזֵר", "לְהֶכְשֵׁירוֹ.", "תַּנֵּי", "אֵין", "בֵּין", "פְצוּעַ", "דַּכָּא", "לְבֵין", "כְּרוּת", "שָׁפְכָה", "אֶלָּא", "הִלְכוֹת", "רוֹפְאִין.", "שֶׁפַּצּוּעַ", "דַּכָּא", "חוֹזֵר.", "שֶׁבִּכְרוּת", "שָׁפְכָה", "אֵינוֹ", "חוֹזֵר.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "רִבִּי", "יַעֲקֹב", "בַּר", "אַחָא", "בְשֵׁם", "רַב", "יְהוּדָה.", "מֵבִיא", "נֵימוֹלִין", "וּמֹשְׁכִין", "וְקוֹצֵץ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 10).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution4.drop 10).take 5 = ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "חֲנִינָה."]) else
  if p = «rabbi-chiyya» then decide ((attribution4.drop 17).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution4.drop 36).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 39).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-abba» then decide ((attribution4.drop 57).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 57).take 5 = ["רִבִּי", "בָּא", "בְשֵׁם", "רַב", "יְהוּדָה."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution4.drop 117).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אַחָא"]) else
  false

theorem criterion (u l : Prop) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    ((test «rabbi-yehoshua-b-levi» True u l ↔ test «rabbi-yehoshua-b-levi» False u l) ↔ (u ↔ l)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (r u l : Prop) (q : test «rabbi-yehoshua-b-levi» r u l) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    (test «rabbi-yehoshua-b-levi» (¬r) u l ↔ u ∧ l) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.LowerSideReading
