import VerifiedTalmud.Catalog
/-! 3:1:4–5. The sign is the drying of the colocynth, and the Amora identifies it as the colocynth of the open field. The flags mark the colocynth and the open field. Rebbi Mana is left unnamed: the catalog has two Amoraim of that name with the same passages and nothing here decides between them. Once the uppermost fruit forms, the plant immediately dries, so the two signs come close together: “their statements are close to each other”. The flags mark the uppermost knot and the drying. Rebbi Ḥananiah is left unnamed, since several catalog entries share the name. -/
namespace Talmud.ColocynthOfTheValley
open Catalog

def paragraph4 : List String := ["מִשֶּׁיָּבַשׁ", "הַמָּתוֹק.", "פְּקוּעָה.", "אָמַר", "רִבִּי", "מָנָא", "הָהֵן", "פְּקוּעָה", "דְבִקְעָתָא."]
def paragraph5 : List String := ["מִשֶּׁיִּקָּשֵׁר.", "מִשֶּׁיַּעֲשֶׂה", "קְשָׁרִין", "קְשָׁרִין.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "מִכֵּיוָן", "שֶׁנִּתְקַשֵּׁר", "בּוֹ", "קֶשֶׁר", "הָעֶלְיוֹן", "מִיַּד", "הוּא", "יָבֵשׁ.", "וְתַנִּי", "עֲלָהּ", "קְרוֹבִין", "דִּבְרֵיהֶן", "לִהְיוֹת", "שָׁוִין."]

def words : List String := paragraph4 ++ paragraph5
abbrev meantPlant (colocynth valley : Bool) := colocynth && valley
abbrev isDry (upperKnot sweetDried : Bool) := upperKnot || sweetDried

theorem textualCase (v : Bool) :
    ((words.drop 4).take 4 = ["רִבִּי", "מָנָא", "הָהֵן", "פְּקוּעָה"]) ∧
    (meantPlant true v = v ∧ meantPlant false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    ((words.drop 16).take 7 = ["מִכֵּיוָן", "שֶׁנִּתְקַשֵּׁר", "בּוֹ", "קֶשֶׁר", "הָעֶלְיוֹן", "מִיַּד", "הוּא"]) ∧
    (isDry true s = true ∧ isDry false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ColocynthOfTheValley
