import VerifiedTalmud.Catalog
/-! 87a:9. Rav Ḥisda: after her flesh had worn out the flesh became soft again. The flag marks that she had aged. The wrinkles smoothed out and her beauty returned. The flags mark old age and the restoration. -/
namespace Talmud.SarahYouthRestored
open Catalog

def words : List String := ["(בראשית", "יח,", "יב)", "אחרי", "בלותי", "היתה", "לי", "עדנה", "אמר", "רב", "חסדא", "אחר", "שנתבלה", "הבשר", "ורבו", "הקמטין", "נתעדן", "הבשר", "ונתפשטו", "הקמטין", "וחזר", "היופי", "למקומו"]

abbrev restored (p : Person) (aged : Bool) : Bool := decide (p = «rav-chisda») && aged
abbrev wrinkles (aged restoredNow : Bool) : Bool := aged && !restoredNow

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 9).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 8 = ["אחרי", "בלותי", "היתה", "לי", "עדנה", "אמר", "רב", "חסדא"]) ∧
    (restored «rav-chisda» a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 16).take 7 = ["נתעדן", "הבשר", "ונתפשטו", "הקמטין", "וחזר", "היופי", "למקומו"]) ∧
    (wrinkles a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SarahYouthRestored
