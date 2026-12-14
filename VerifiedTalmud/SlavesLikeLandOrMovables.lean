import VerifiedTalmud.Catalog
/-! 12a:17–18. The first flag takes slaves to be like land. The second records that they stand within it. Rav Ika son of Rav Ami, to whom both versions are assigned, has no catalog entry. Taking possession of one of ten fields acquires all ten. -/
namespace Talmud.SlavesLikeLandOrMovables
open Catalog

def paragraph17 : List String := ["הניחא", "להך", "לישנא", "דאמר", "רב", "איקא", "בריה", "דרב", "אמי", "עבדי", "כמטלטלי", "דמי", "היינו", "דאי", "עומדין", "בתוכה", "אין", "אי", "לא", "לא"]
def paragraph18 : List String := ["אלא", "להך", "לישנא", "דאמר", "עבדי", "כמקרקעי", "דמי", "למה", "לי", "עומדין", "בתוכה", "הא", "אמר", "שמואל", "מכר", "לו", "עשר", "שדות", "בעשר", "מדינות", "כיון", "שהחזיק", "באחת", "מהן", "קנה", "כולן"]

def words : List String := paragraph17 ++ paragraph18
abbrev acquiredWithLand (likeLand standingInside : Bool) := likeLand || standingInside

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 32).take 3 = ["אמר", "שמואל", "מכר"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 11 = ["עבדי", "כמטלטלי", "דמי", "היינו", "דאי", "עומדין", "בתוכה", "אין", "אי", "לא", "לא"]) ∧
    (acquiredWithLand l s = false ↔ l = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (fields held : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 12 = ["מכר", "לו", "עשר", "שדות", "בעשר", "מדינות", "כיון", "שהחזיק", "באחת", "מהן", "קנה", "כולן"]) ∧
    (fields = 10 → held = 1 → fields - held = 9) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SlavesLikeLandOrMovables
