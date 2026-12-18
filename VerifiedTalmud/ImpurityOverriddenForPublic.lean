import VerifiedTalmud.Catalog
/-! 33a:1–2. The flag says whether impurity is merely overridden. Slaughter immediately after placing hands. -/
namespace Talmud.ImpurityOverriddenForPublic
open Catalog

def paragraph1 : List String := ["מכלל", "דתרוייהו", "סבירא", "להו", "טומאה", "דחויה", "היא", "בצבור"]
def paragraph2 : List String := ["לימא", "מסייע", "ליה", "כל", "הסמיכות", "שהיו", "שם", "קורא", "עליהן", "אני", "תכף", "לסמיכה", "שחיטה"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted3266 (overridden : Bool) : Bool := !overridden

theorem textualCase  :
    ((words.drop 0).take 8 = ["מכלל", "דתרוייהו", "סבירא", "להו", "טומאה", "דחויה", "היא", "בצבור"]) ∧
    (permitted3266 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 3 = ["תכף", "לסמיכה", "שחיטה"]) ∧
    (permitted3266 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityOverriddenForPublic
