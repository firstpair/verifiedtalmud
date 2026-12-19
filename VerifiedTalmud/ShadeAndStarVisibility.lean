import VerifiedTalmud.Catalog
/-! 2:3:1. Use equal area units for the two complementary parts of an uneven roof. The strict comparison is equivalent to shade covering more than half. A tie fails this test. Take a thick, otherwise qualifying sukkah. Its validity is unchanged by star visibility, so a proposed star requirement would differ precisely when no stars can be seen. -/
namespace Talmud.ShadeAndStarVisibility
open Catalog

def words : List String := ["משנה:", "סוּכָּה", "הַמְדוּבְלֶלֶת", "שֶׁצִּילָּתָהּ", "מְרוּבָּה", "מֵחַמָּתָהּ", "כְּשֵׁירָה.", "הַמְעוּבָּה", "כְמִין", "בַּיִת", "אַף", "עַל", "פִּי", "שֶׁאֵין", "הַכּוֹכָבִים", "נִרְאִים", "מִתּוֹכָהּ", "כְּשֵׁירָה:"]

def uneven (shade sun : Nat) := sun < shade
def dense (_stars : Bool) := true

theorem textualCase (s u : Nat) :
    ((words.drop 1).take 6 = ["סוּכָּה", "הַמְדוּבְלֶלֶת", "שֶׁצִּילָּתָהּ", "מְרוּבָּה", "מֵחַמָּתָהּ", "כְּשֵׁירָה."]) ∧
    ((uneven s u ↔ s + u < 2*s) ∧ ¬ uneven u u) := by
  refine ⟨by decide, ?_⟩
  unfold uneven
  omega

theorem consequence (stars : Bool) :
    ((words.drop 7).take 3 = ["הַמְעוּבָּה", "כְמִין", "בַּיִת"] ∧
     (words.drop 10).take 8 = ["אַף", "עַל", "פִּי", "שֶׁאֵין", "הַכּוֹכָבִים", "נִרְאִים", "מִתּוֹכָהּ", "כְּשֵׁירָה:"]) ∧
    (dense stars = dense (!stars) ∧ (dense stars ≠ stars ↔ stars = false)) := by
  refine ⟨by decide, ?_⟩
  cases stars <;> decide

end Talmud.ShadeAndStarVisibility
