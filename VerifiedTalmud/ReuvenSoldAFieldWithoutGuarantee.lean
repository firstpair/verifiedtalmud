import VerifiedTalmud.Catalog
/-! 14a:11–12. The first flag marks a sale with a property guarantee, the second the version that extends it. Some say Abaye lets Reuven contest even without a guarantee, since he does not want Shimon to have a grievance against him. The first flag marks that Shimon took possession, the second a sale without guarantee. Abaye says that before he takes possession he may retract. -/
namespace Talmud.ReuvenSoldAFieldWithoutGuarantee
open Catalog

def paragraph11 : List String := ["איכא", "דאמרי", "אפי'", "שלא", "באחריות", "נמי", "דא\"ל", "לא", "ניחא", "לי", "דליהוי", "לשמעון", "תרעומת", "עלי"]
def paragraph12 : List String := ["ואמר", "אביי", "ראובן", "שמכר", "שדה", "לשמעון", "שלא", "באחריות", "ויצאו", "עליה", "עסיקין", "עד", "שלא", "החזיק", "בה"]

def words : List String := paragraph11 ++ paragraph12
abbrev reuvenContests (guarantee secondVersion : Bool) : Bool := guarantee || secondVersion
abbrev mayRetract (possessed withoutGuarantee : Bool) : Bool := !possessed || !withoutGuarantee

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 3 = ["ואמר", "אביי", "ראובן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 7 = ["לא", "ניחא", "לי", "דליהוי", "לשמעון", "תרעומת", "עלי"]) ∧
    (reuvenContests g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 22).take 7 = ["ויצאו", "עליה", "עסיקין", "עד", "שלא", "החזיק", "בה"]) ∧
    (mayRetract false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ReuvenSoldAFieldWithoutGuarantee
