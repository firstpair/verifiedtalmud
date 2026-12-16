import VerifiedTalmud.Catalog
/-! 70b:1. The stipulation on 70a leaves the designation uncertain. The two flags summarize the requirements listed here, including northern slaughter and blood placement alongside the waving of breast and thigh. The restrictive rule for a guilt offering governs both dimensions. The first period includes the day and the following night. -/
namespace Talmud.RequirementsUnderEitherOfferingDesignation
open Catalog

def words : List String := ["שחיטתו", "בצפון", "וטעון", "מתנת", "בהונות", "וסמיכה", "ונסכים", "ותנופה", "וחזה", "ושוק", "ונאכל", "לזכרי", "כהונה", "ליום", "ולילה"]

abbrev combined768 (guilt peace : Bool) := guilt && peace
abbrev eat768 (malePriest firstPeriod : Bool) := malePriest && firstPeriod

theorem textualCase (g p : Bool) :
    ((words.drop 0).take 10 = ["שחיטתו", "בצפון", "וטעון", "מתנת", "בהונות", "וסמיכה", "ונסכים", "ותנופה", "וחזה", "ושוק"]) ∧
    (combined768 g p = false ↔ g = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

theorem consequence (m t : Bool) :
    ((words.drop 10).take 5 = ["ונאכל", "לזכרי", "כהונה", "ליום", "ולילה"]) ∧
    (eat768 m t = true ↔ m = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

end Talmud.RequirementsUnderEitherOfferingDesignation
