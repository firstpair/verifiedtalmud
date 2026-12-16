import VerifiedTalmud.Catalog
/-! 4:3:2. Translate the historical statutory expression arithmetically. This count is specific to the first category in the passage. Record the requirement of a favorable assessment in the first clause. An absent assessment and a negative one both fail that prerequisite. -/
namespace Talmud.TheAssessmentAndTheStatutoryNumber
open Catalog

def words : List String := ["הלכה:", "הָאִשָּׁה", "שֶׁנָּדְרָה", "בַנָּזִיר", "כול׳.", "מַלְקוּת", "תּוֹרָה", "אַרְבָּעִים", "חָסֵר", "אַחַת.", "אוֹמְדִין", "אוֹתוֹ.", "אִם", "יֵשׁ", "מַלְקִין", "אוֹתוֹ", "וְאִם", "לָאו", "אֵין", "מַלְקִין", "אוֹתוֹ.", "מַכּוֹת", "מַרְדּוּת", "חוֹבְטִין", "אוֹתוֹ", "עַד", "שֶיְּקַבֵּל", "אוֹ", "עַד", "שֶׁתֵּצֵא", "נַפְשׁוֹ."]

abbrev statutory1128 : Nat := 40 - 1
abbrev barred1128 (assessed able : Bool) := !(assessed && able)

theorem textualCase  :
    ((words.drop 5).take 5 = ["מַלְקוּת", "תּוֹרָה", "אַרְבָּעִים", "חָסֵר", "אַחַת."]) ∧
    (statutory1128 = 39 ∧ statutory1128 < 40) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 10).take 11 = ["אוֹמְדִין", "אוֹתוֹ.", "אִם", "יֵשׁ", "מַלְקִין", "אוֹתוֹ", "וְאִם", "לָאו", "אֵין", "מַלְקִין", "אוֹתוֹ."]) ∧
    (barred1128 a b = true ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheAssessmentAndTheStatutoryNumber
