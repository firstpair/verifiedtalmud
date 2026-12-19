import VerifiedTalmud.Catalog
/-! 2a:4. Permitted. All the more. -/
namespace Talmud.NewSpringFortiori
open Catalog

def words : List String := ["גמ׳", "השתא", "יש", "לומר", "ממעיין", "שיצא", "בתחילה", "דאתי", "לאינפולי", "משקין", "ממעיין", "שלא", "יצא", "בתחילה", "דלא", "אתי", "לאינפולי", "מיבעיא"]

abbrev permitted4945 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["השתא", "יש", "לומר", "ממעיין", "שיצא", "בתחילה"]) ∧
    (permitted4945 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["ממעיין", "שלא", "יצא", "בתחילה", "דלא", "אתי", "לאינפולי", "מיבעיא"]) ∧
    (permitted4945 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewSpringFortiori
