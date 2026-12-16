import VerifiedTalmud.Catalog
/-! 35a:6. Use the classification of this teaching for matza. Spelt joins wheat, while oats and rye join barley. Neither rice nor millet belongs to the combined list. -/
namespace Talmud.TheGrainFamiliesForMatza
open Catalog

def words : List String := ["גמ׳", "תנא", "כוסמין", "מין", "חיטין", "שיבולת", "שועל", "ושיפון", "מין", "שעורין", "כוסמין", "גולבא", "שיפון", "דישרא", "שיבולת", "שועל", "שבילי", "תעלא", "הני", "אין", "אורז", "ודוחן", "לא"]

abbrev wheat196 := ["חיטין", "כוסמין"]
abbrev barley196 := ["שעורין","שיבולת שועל","שיפון"]
abbrev grains196 := wheat196 ++ barley196

theorem textualCase  :
    ((words.drop 2).take 8 = ["כוסמין", "מין", "חיטין", "שיבולת", "שועל", "ושיפון", "מין", "שעורין"]) ∧
    ("כוסמין" ∈ wheat196 ∧ "שיבולת שועל" ∈ barley196 ∧ "שיפון" ∈ barley196 ∧ grains196.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 5 = ["הני", "אין", "אורז", "ודוחן", "לא"]) ∧
    ("אורז" ∉ grains196 ∧ "דוחן" ∉ grains196) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGrainFamiliesForMatza
