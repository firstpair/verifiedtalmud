import VerifiedTalmud.Catalog
/-! 4:1:5. Hold the Sabbath circumstances and the other requirements of the preceding discussion fixed. If there is no alternative of the same kind, both readings yield the same result. Read the final words as allowing a preference for this produce despite an available substitute. The comparison isolates the extra case without changing the rule after nightfall. -/
namespace Talmud.PreferenceAmongProduceOfOneKind
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "בְּשֶׁאֵין", "לוֹ", "מֵאוֹתוֹ", "הַמִּין.", "וַאֲפִילוּ", "יֵשׁ", "לוֹ", "מֵאוֹתוֹ", "הַמִּין.", "הֵי", "צַד", "תִּאוּב."]

abbrev strict1041 (alternative : Bool) := !alternative
abbrev wider1041 (alternative preferred : Bool) := !alternative || preferred

theorem textualCase (p : Bool) :
    ((words.drop 0).take 6 = ["עַד", "כְּדוֹן", "בְּשֶׁאֵין", "לוֹ", "מֵאוֹתוֹ", "הַמִּין."]) ∧
    (wider1041 false p = strict1041 false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a p : Bool) :
    ((words.drop 6).take 8 = ["וַאֲפִילוּ", "יֵשׁ", "לוֹ", "מֵאוֹתוֹ", "הַמִּין.", "הֵי", "צַד", "תִּאוּב."]) ∧
    (wider1041 a p ≠ strict1041 a ↔ a = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.PreferenceAmongProduceOfOneKind
