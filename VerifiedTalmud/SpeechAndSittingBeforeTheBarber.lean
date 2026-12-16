import VerifiedTalmud.Catalog
/-! 4:6:4. Take spoken to mean an objection in any language. Leave the authority of a relative as a parameter. Sitting alone supplies no spoken protest. Changing the answer about relatives affects only a relative making a protest in this model. -/
namespace Talmud.SpeechAndSittingBeforeTheBarber
open Catalog

def words : List String := ["גִּילַּח", "אוֹ", "שֶׁגִּילְּחוּהוּ", "קְרוֹבִים.", "מִיחָה", "אוֹ", "שֶׁמִּיחוּהוּ", "קְרוֹבִים", "בְּכָל", "לְשׁוֹנוֹת", "כְּמִי", "שֶׁמִּיחָה.", "יָשַׁב", "לוֹ", "לִפְנֵי", "הַסַּפָּר", "כְּמִי", "שֶׁלֹּא", "מִיחָה.", "קָרוֹב", "מָהוּ", "שֶׁיִּמְחֶה."]

abbrev protest400 (spoken relative permittedRelative : Bool) := spoken && (!relative || permittedRelative)

theorem textualCase (r : Bool) :
    ((words.drop 8).take 4 = ["בְּכָל", "לְשׁוֹנוֹת", "כְּמִי", "שֶׁמִּיחָה."]) ∧
    (protest400 true false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s r : Bool) :
    ((words.drop 12).take 10 = ["יָשַׁב", "לוֹ", "לִפְנֵי", "הַסַּפָּר", "כְּמִי", "שֶׁלֹּא", "מִיחָה.", "קָרוֹב", "מָהוּ", "שֶׁיִּמְחֶה."]) ∧
    (protest400 s r true ≠ protest400 s r false ↔ s = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.SpeechAndSittingBeforeTheBarber
