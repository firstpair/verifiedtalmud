import VerifiedTalmud.Catalog
/-! 11:6:1. Track accuracy in the first coordinate and the specific objection to invoking foreign worship in the second. Changing the attribution preserves the comparison with the actual state. For both purity states a matching declaration is correct while the attribution remains objectionable. -/
namespace Talmud.CorrectRulingsAndFalseAttribution
open Catalog

def words : List String := ["משנה:", "הַמִּתְנַבֵּא", "בְשֵׁם", "עֲבוֹדָה", "זָרָה", "וְאוֹמֵר", "כָּךְ", "אָמְרָה", "עֲבוֹדָה", "זָרָה", "אֲפִלּוּ", "כִּוֵון", "אֶת", "הַהֲלָכָה", "לְטַמֵּא", "אֶת", "הַטָּמֵא", "וּלְטַהֵר", "אֶת", "הַטָּהוֹר.", "הַבָּא", "עַל", "אֵשֶׁת", "אִישׁ", "כֵּיוָן", "שֶׁנִּכְנְסָה", "לִרְשׁוּת", "הַבַּעַל", "מִן", "הַנִּישּׂוּאִין", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "נִבְעָלָה", "הַבָּא", "עָלֶיהָ", "הֲרֵי", "זֶה", "בְּחֶנֶק.", "וְזוֹמְמֵי", "בַת", "כֹּהֵן", "ובוֹעֲלָהּ.", "הָא", "כָל", "הַזּוֹמְמִין", "מַקְדִּימִין", "לְאוֹתָהּ", "מִיתָה", "חוּץ", "מִזּוֹמְמֵי", "בַת", "כֹּהֵן", "וּבוֹעֲלָהּ:"]

abbrev report419 (foreignSource actual declared : Bool) := (actual == declared, foreignSource)

theorem textualCase (a d : Bool) :
    ((words.drop 1).take 9 = ["הַמִּתְנַבֵּא", "בְשֵׁם", "עֲבוֹדָה", "זָרָה", "וְאוֹמֵר", "כָּךְ", "אָמְרָה", "עֲבוֹדָה", "זָרָה"]) ∧
    ((report419 true a d).1 = (report419 false a d).1 ∧ report419 true a d ≠ report419 false a d) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (p : Bool) :
    ((words.drop 10).take 10 = ["אֲפִלּוּ", "כִּוֵון", "אֶת", "הַהֲלָכָה", "לְטַמֵּא", "אֶת", "הַטָּמֵא", "וּלְטַהֵר", "אֶת", "הַטָּהוֹר."]) ∧
    (report419 true p p = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CorrectRulingsAndFalseAttribution
