import VerifiedTalmud.Catalog
/-! 4:3:1. For the ordinary pot with no previous cover, the daylight boundary matters. The separate pitcher clause is outside this model. After darkness the replacement of an earlier cover is distinguished from an initial covering. -/
namespace Talmud.RestoringACoverAfterDark
open Catalog

def words : List String := ["משנה:", "אִם", "לֹא", "כִיסָּהוּ", "מִבְּעוֹד", "יוֹם", "לֹא", "יְכַסֶּנּוּ", "מִשֶּׁתֶּחְשַׁךְ.", "כִּיסָּהוּ", "וְנִתְגַּלָּה", "מוּתָּר", "לְכַסּוֹתוֹ.", "מְמַלֵּא", "אֶת", "הַקִּיתוֹן", "וְנוֹתֵן", "לְתַחַת", "הַכַּר", "אוֹ", "תַחַת", "הַכֶּסֶת:"]

abbrev restore422 (beforeDark previouslyCovered : Bool) := beforeDark || previouslyCovered

theorem textualCase (d : Bool) :
    ((words.drop 1).take 8 = ["אִם", "לֹא", "כִיסָּהוּ", "מִבְּעוֹד", "יוֹם", "לֹא", "יְכַסֶּנּוּ", "מִשֶּׁתֶּחְשַׁךְ."]) ∧
    (restore422 d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 9).take 4 = ["כִּיסָּהוּ", "וְנִתְגַּלָּה", "מוּתָּר", "לְכַסּוֹתוֹ."]) ∧
    (restore422 d true ≠ restore422 d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RestoringACoverAfterDark
