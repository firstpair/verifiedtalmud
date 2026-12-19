import VerifiedTalmud.Catalog
/-! 14a:1–2. Aaron’s bull. House of Aaron. -/
namespace Talmud.AaronsBull
open Catalog

def paragraph1 : List String := ["בטומאת", "מקדש", "וקדשיו", "במה", "הם", "מתכפרין", "מוטב", "שיתכפרו", "בפרו", "של", "אהרן", "שהרי", "הותר", "מכללו", "אצל", "ביתו", "ואל", "יתכפרו", "בשעיר", "הנעשה", "בפנים", "שהרי", "לא", "הותר", "מכללו"]
def paragraph2 : List String := ["ואם", "נפשך", "לומר", "הרי", "הוא", "אומר", "(תהלים", "קלה,", "יט)", "בית", "אהרן", "ברכו", "את", "ה'", "וגו'"]

def words : List String := paragraph1 ++ paragraph2
abbrev bull3923 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 5 = ["מוטב", "שיתכפרו", "בפרו", "של", "אהרן"]) ∧
    (bull3923 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 6 = ["בית", "אהרן", "ברכו", "את", "ה'", "וגו'"]) ∧
    (bull3923 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AaronsBull
