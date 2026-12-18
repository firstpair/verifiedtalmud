import VerifiedTalmud.Catalog
/-! 87b:4. The flag says whether the witnesses sign in another language. Mixed language is valid. -/
namespace Talmud.HebrewAndGreekWitnesses
open Catalog

def words : List String := ["וליתכשר", "האי", "בשני", "עדים", "עברים", "וליתכשר", "האי", "בשני", "עדים", "יונים", "דתנן", "גט", "שכתבו", "עברית", "ועדיו", "יונית", "יונית", "ועדיו", "עברית", "כשר"]

abbrev valid3177 (mixedLanguage : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["וליתכשר", "האי", "בשני", "עדים", "עברים"]) ∧
    (valid3177 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 9 = ["גט", "שכתבו", "עברית", "ועדיו", "יונית", "יונית", "ועדיו", "עברית", "כשר"]) ∧
    (valid3177 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HebrewAndGreekWitnesses
