import VerifiedTalmud.Catalog
/-! 9a:5–6. The first flag marks a killing in a downward motion, the second Rav Hisda’s view. Downward he is exiled, as a Jew would be; upward he is killed. The first flag marks that the severer case (downward) suffices with exile, the second that the lighter case (upward) is punished more harshly. Rava argues an a fortiori against this. -/
namespace Talmud.ResidentAlienKillingDownward
open Catalog

def paragraph5 : List String := ["אמר", "רב", "חסדא", "ל\"ק", "כאן", "שהרגו", "דרך", "ירידה", "כאן", "שהרגו", "דרך", "עלייה", "דרך", "ירידה", "דישראל", "גלי", "איהו", "נמי", "סגי", "ליה", "בגלות", "דרך", "עלייה", "דישראל", "פטור", "הוא", "נהרג"]
def paragraph6 : List String := ["א\"ל", "רבא", "ולאו", "ק\"ו", "הוא", "ומה", "דרך", "ירידה", "דישראל", "גלי", "איהו", "נמי", "סגי", "ליה", "בגלות", "דרך", "עלייה", "דישראל", "פטור", "איהו", "נהרג"]

def words : List String := paragraph5 ++ paragraph6
abbrev alienExiled (downward hisdaView : Bool) : Bool := downward && hisdaView
abbrev inferenceHolds (severeCaseLenient lighterCaseStricter : Bool) : Bool := !(severeCaseLenient && lighterCaseStricter)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 28).take 2 = ["רבא", "ולאו"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 8 = ["כאן", "שהרגו", "דרך", "ירידה", "כאן", "שהרגו", "דרך", "עלייה"]) ∧
    (alienExiled d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 32).take 10 = ["ומה", "דרך", "ירידה", "דישראל", "גלי", "איהו", "נמי", "סגי", "ליה", "בגלות"]) ∧
    (inferenceHolds true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResidentAlienKillingDownward
