import VerifiedTalmud.Catalog
/-! 12:3:2. Read Psalm 88 verse 6 as applied here. Hold other conditions fixed for one personal commandment. The widow’s housing rights are outside this test. Compare someone initially bound with someone exempt from the same commandment. -/
namespace Talmud.FreedomAmongTheDead
open Catalog

def words : List String := ["הלכה:", "אַלְמָנָה", "שֶׁאָמְרָה", "אֵי", "אֶפְשִׁי", "לָזוּז", "מִבֵּית", "בַּעֲלִי", "כול׳.", "כְּתִיב", "בַּמֵּתִים", "חָפְשִׁי", "כֵּיוָן", "שֶׁמֵּת", "אָדָם", "נַעֲשֶׂה", "חָפְשִׁי", "מִן", "הַמִּצְוֹת."]

abbrev binds1788 (otherwiseBound dead : Bool) := otherwiseBound && !dead

theorem textualCase (b : Bool) :
    ((words.drop 9).take 10 = ["כְּתִיב", "בַּמֵּתִים", "חָפְשִׁי", "כֵּיוָן", "שֶׁמֵּת", "אָדָם", "נַעֲשֶׂה", "חָפְשִׁי", "מִן", "הַמִּצְוֹת."]) ∧
    (binds1788 b false ≠ binds1788 b true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (d : Bool) :
    ((words.drop 12).take 7 = ["כֵּיוָן", "שֶׁמֵּת", "אָדָם", "נַעֲשֶׂה", "חָפְשִׁי", "מִן", "הַמִּצְוֹת."]) ∧
    (binds1788 true d = binds1788 false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FreedomAmongTheDead
