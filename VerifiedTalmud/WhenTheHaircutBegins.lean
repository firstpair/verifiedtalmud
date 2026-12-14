import VerifiedTalmud.Catalog
/-! 1:2:3. The flags select the final answer, say he was wrapped in the barber’s sheet, and say the cutting began. At first the haircut begins only when the cutting begins. A man who sat for a haircut and heard that his father died finishes his head, so the haircut began earlier: it begins once he is wrapped in the sheet. -/
namespace Talmud.WhenTheHaircutBegins
open Catalog

def words : List String := ["לִפְנֵי", "הַסַּפָּר", "סָמוּךְ", "לַמִּנְחָה", "עַד", "שֶׁיִּתְפַּלֵּל.", "לֹא", "יִכָּנֵס", "לַמֶּרְחָץ.", "הַתְחָלַת", "הַסַּפָּר", "אֵי", "זוֹ", "הִיא.", "מִשֶּׁיַּתְחִיל", "לְגַלֵּחַ.", "וְהָתַנֵּי.", "יָשַׁב", "לוֹ", "לְגַלֵּחַ.", "בָּאוּ", "וְאָמְרוּ", "לוֹ.", "מֵת", "אָבִיו.", "הֲרֵי", "זֶה", "מַשְׁלִים", "אֶת", "רֹאשׁוֹ.", "אֶחַד", "הַמְגַלֵּחַ", "וְאֶחָד", "הַמִּתְגַּלֵּחַ.", "לֹא", "אַתְיָא", "אֶלָּא", "מִשֶּׁיִתְעַטֵּף", "בְּלוֹנְטִית."]

abbrev begun (finalView wrapped cut : Bool) := if finalView then wrapped || cut else cut

theorem textualCase (w c : Bool) :
    ((words.drop 9).take 4 = ["הַתְחָלַת", "הַסַּפָּר", "אֵי", "זוֹ"]) ∧
    (begun false w c = c) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

theorem consequence (w c : Bool) :
    ((words.drop 34).take 4 = ["לֹא", "אַתְיָא", "אֶלָּא", "מִשֶּׁיִתְעַטֵּף"]) ∧
    (begun true true c = true ∧ (begun true w c = false ↔ w = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.WhenTheHaircutBegins
