import VerifiedTalmud.Catalog
/-! 5:3:1. The first flag marks that formula, the second repeating “we thank”; either one leads to silencing. The first flag marks an error, the second refusing. Another person replaces him, and the replacement may not refuse at that moment. -/
namespace Talmud.SilencedForTheBirdsNest
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "עַל", "קַן", "צִפּוֹר", "יַגִּיעוּ", "רַחֲמֶיךָ", "וְעַל", "טוֹב", "יִזָּכֵר", "שִׁמְךָ", "מוֹדִים", "מוֹדִים", "מְשַׁתְּקִין", "אוֹתוֹ.", "הָעוֹבֵר", "לִפְנֵי", "הַתֵּיבָה", "וְטָעָה", "יַעֲבוֹר", "אַחֵר", "תַּחְתָּיו", "וְלֹא", "יְהֵא", "סַרְבָּן", "בְּאוֹתָהּ", "שָׁעָה.", "וּמֵאַיִן", "הוּא", "מַתְחִיל", "מִתְּחִילַּת", "בְּרָכָה", "שֶׁטָּעָה", "זֶה."]

abbrev silenced (birdsNest weThankTwice : Bool) : Bool := birdsNest || weThankTwice
abbrev replaced (erred refuses : Bool) : Bool := erred && !refuses

theorem textualCase (b t : Bool) :
    ((words.drop 1).take 6 = ["הָאוֹמֵר", "עַל", "קַן", "צִפּוֹר", "יַגִּיעוּ", "רַחֲמֶיךָ"]) ∧
    (silenced true t = true ∧ silenced b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases t <;> decide

theorem consequence (r : Bool) :
    ((words.drop 19).take 3 = ["יַעֲבוֹר", "אַחֵר", "תַּחְתָּיו"]) ∧
    (replaced true false = true ∧ replaced false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SilencedForTheBirdsNest
