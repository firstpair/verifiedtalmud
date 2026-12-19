import VerifiedTalmud.Catalog
/-! 1:4:1. In this capital case assume testimony is already taken and the other conditions for conspiring witnesses are met. A verdict must have been reached while the intended victim is still alive. Test the initial stage separately from the period after judgment. The window in the Sages’ reading also excludes the subsequent stage required in the opposing reading. -/
namespace Talmud.TheVerdictAndTheWitnesses
open Catalog

def words : List String := ["משנה:", "אֵין", "הָעֵדִים", "זוֹמְמִים", "נֶהֱרָגִין", "עַד", "שֶׁיִּגָּמֵר", "הַדִּין", "שֶׁהֲרֵי", "הַצְּדוּקִין", "אוֹמְרִים", "עַד", "שֶׁיֵיהָרֵג", "שֶׁנֶּאֱמַר", "נֶפֶשׁ", "תַּחַת", "נָפֶשׁ.", "אָמְרוּ", "לָהֶן", "חֲכָמִים", "וַהֲלֹא", "כְבָר", "נֶאֱמַר", "וַעֲשִׂיתֶם", "לֹו", "כַּאֲשֶׁר", "זָמַם", "לַעֲשׂוֹת", "לְאָחִיו", "וַהֲרֵי", "אָחִיו", "קַיָים.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "נֶפֶשׁ", "תַּחַת", "נָפֶשׁ.", "יָכוֹל", "מִשֶּׁקִּבְּלוּ", "עֵדוּתָן", "יֵיהָרֵגוּ", "תַּלְמוּד", "לוֹמַר", "נֶפֶשׁ", "תַּחַת", "נָפֶשׁ", "הָא", "אֵינָן", "נֶהֱרָגִין", "עַד", "שֶׁיִיגָּמֵר", "הַדִּין:"]

def interval (verdict executed : Bool) := verdict && !executed

theorem textualCase (judgment carried : Bool) :
    ((words.drop 5).take 3 = ["עַד", "שֶׁיִּגָּמֵר", "הַדִּין"] ∧
     (words.drop 29).take 3 = ["וַהֲרֵי", "אָחִיו", "קַיָים."]) ∧
    (interval judgment carried = true ↔ judgment = true ∧ carried = false) := by
  refine ⟨by decide, ?_⟩
  cases judgment <;> cases carried <;> decide

theorem consequence  :
    ((words.drop 39).take 4 = ["יָכוֹל", "מִשֶּׁקִּבְּלוּ", "עֵדוּתָן", "יֵיהָרֵגוּ"]) ∧
    (interval false false = false ∧ interval true false = true ∧ interval true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheVerdictAndTheWitnesses
