import VerifiedTalmud.Catalog
/-! 8:3:2. Compare the opening ruling in paragraph 1 with the proposed extension during the restricted generations. The specific pair is Ammon and Moab. The other pair is Edom and Egypt. The discussion invokes a particular account of hiring and counsel. The model tests the scope of its inference, without treating the account as a general statement about behavior. -/
namespace Talmud.TheScopeOfTheMoabiteReading
open Catalog

def words : List String := ["הלכה:", "עַמּוֹנִי", "וּמוֹאָבִי", "אֲסוּרִין", "כול׳.", "עַמּוֹנִי", "וְלֹא", "עַמּוֹנִית.", "מוֹאָבִי", "וְלֹא", "מוֹאָבִית.", "וְדִכְוָותָהּ", "אֲדוֹמִי", "וְלֹא", "אֲדוֹמִית.", "מִצְרִי", "וְלֹא", "מִצְרִית.", "כְּתִיב", "עַל", "דְּבַר", "אֲשֶׁר", "לֹא", "קִדְּמוּ", "אֶתְכֶם", "בַּלֶּחֶם", "וּבַמַּיִם.", "הָיָה", "לָהֶם", "לַנָּשִׁים", "לְקַדֵּם.", "כְּתִיב", "אֲשֶׁר", "שָׂכַר", "עָלֶיךָ", "וַאֲשֶׁר", "יָעַץ.", "מִי", "דַרְכּוֹ", "לִשְׂכוֹר.", "הָאִישׁ", "וְלֹא", "הָאִשָּׁה.", "מִי", "דַרְכּוֹ", "לְיָעֵץ.", "הָאִישׁ", "וְלֹא", "הָאִשָּׁה."]

abbrev excluded1851 (specific female : Bool) := !(specific && female)
abbrev extended1851 (female : Bool) := !female

theorem textualCase (s f : Bool) :
    ((words.drop 5).take 6 = ["עַמּוֹנִי", "וְלֹא", "עַמּוֹנִית.", "מוֹאָבִי", "וְלֹא", "מוֹאָבִית."] ∧
     (words.drop 11).take 7 = ["וְדִכְוָותָהּ", "אֲדוֹמִי", "וְלֹא", "אֲדוֹמִית.", "מִצְרִי", "וְלֹא", "מִצְרִית."]) ∧
    (excluded1851 s f ≠ extended1851 f ↔ s = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 37).take 6 = ["מִי", "דַרְכּוֹ", "לִשְׂכוֹר.", "הָאִישׁ", "וְלֹא", "הָאִשָּׁה."] ∧
     (words.drop 43).take 6 = ["מִי", "דַרְכּוֹ", "לְיָעֵץ.", "הָאִישׁ", "וְלֹא", "הָאִשָּׁה."]) ∧
    (excluded1851 true f ≠ excluded1851 false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheScopeOfTheMoabiteReading
