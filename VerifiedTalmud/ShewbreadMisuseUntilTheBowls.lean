import VerifiedTalmud.Catalog
/-! 9a:12–13. The first flag marks consecration, the second the burning of the bowls of frankincense. Misuse applies from consecration until the bowls are offered. Once the bowls are offered the bread may be eaten by priests: one is liable for piggul, notar and impurity, and misuse no longer applies. The two liabilities never hold together. -/
namespace Talmud.ShewbreadMisuseUntilTheBowls
open Catalog

def paragraph12 : List String := ["לחם", "הפנים", "מועלין", "בו", "משהוקדשה", "קרם", "בתנור", "הוכשר", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ולהסדר", "על", "גבי", "השולחן"]
def paragraph13 : List String := ["קרבו", "הבזיכין", "חייבין", "עליו", "משום", "פיגול", "נותר", "וטמא", "ואין", "בו", "מעילה"]

def words : List String := paragraph12 ++ paragraph13
abbrev meilah (consecrated bowlsOffered : Bool) := consecrated && !bowlsOffered
abbrev piggulLiable (consecrated bowlsOffered : Bool) := consecrated && bowlsOffered

theorem textualCase (c b : Bool) :
    ((words.drop 0).take 5 = ["לחם", "הפנים", "מועלין", "בו", "משהוקדשה"]) ∧
    (meilah c b = true ↔ c = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (c b : Bool) :
    ((words.drop 17).take 11 = ["קרבו", "הבזיכין", "חייבין", "עליו", "משום", "פיגול", "נותר", "וטמא", "ואין", "בו", "מעילה"]) ∧
    (piggulLiable c b = true → meilah c b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.ShewbreadMisuseUntilTheBowls
