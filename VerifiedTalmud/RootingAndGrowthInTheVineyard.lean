import VerifiedTalmud.Catalog
/-! 116a:6. The first branch uses rooting without requiring a separate report of subsequent growth. For the transferred plant the relevant change is additional growth in the vineyard. -/
namespace Talmud.RootingAndGrowthInTheVineyard
open Catalog

def words : List String := ["הא", "כיצד", "זרוע", "מעיקרו", "בהשרשה", "זרוע", "ובא", "הוסיף", "אין", "לא", "הוסיף", "לא"]

abbrev prohibited406 (original rooted growth : Bool) := if original then rooted else growth

theorem textualCase (r g : Bool) :
    ((words.drop 2).take 3 = ["זרוע", "מעיקרו", "בהשרשה"]) ∧
    (prohibited406 true r g = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 5).take 7 = ["זרוע", "ובא", "הוסיף", "אין", "לא", "הוסיף", "לא"]) ∧
    (prohibited406 false true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RootingAndGrowthInTheVineyard
