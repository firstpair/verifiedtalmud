import VerifiedTalmud.Catalog
/-! 11:4:2. Two parallel phrases in Rabbi Yoḥanan’s reading and the following inference. -/
namespace Talmud.TwoGenerationsWording
open Catalog

def words : List String := ["הלכה:", "הָאִשָּׁה", "שֶׁנִּתְעָרַב", "וַולְדָּהּ", "כול׳.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "כֵּינִי", "מַתְנִיתָא.", "לְנָשֵׁי", "בְנֵי", "הַכַּלָּה", "לְנָשֵׁי", "בְנֵי", "הַזְּקֵינָה.", "אָמַר", "רִבִּי", "חַגַּיי.", "זֹאת", "אוֹמֶרֶת", "שֶׁמּוּתָּר", "אָדָם", "לִישָּׂא", "אֶת", "אֵשֶׁת", "בֶּן", "אָחִיו."]

def reading (p : Person) (older : Bool) := if p = «rabbi-yochanan-b-napacha» then (words.drop (if older then 13 else 10)).take 3 else []
def conclusion (p : Person) := if p = «rabbi-haggai» then words.drop 25 else []
theorem same : (reading «rabbi-yochanan-b-napacha» true).take 2 = (reading «rabbi-yochanan-b-napacha» false).take 2 ∧ reading «rabbi-yochanan-b-napacha» true ≠ reading «rabbi-yochanan-b-napacha» false := by decide
theorem shift : (reading «rabbi-yochanan-b-napacha» true).getLast? = some "הַזְּקֵינָה." ∧
    (reading «rabbi-yochanan-b-napacha» false).getLast? = some "הַכַּלָּה" ∧ conclusion «rabbi-haggai» = ["אֵשֶׁת","בֶּן","אָחִיו."] := by decide

end Talmud.TwoGenerationsWording
