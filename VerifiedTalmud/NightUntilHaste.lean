import VerifiedTalmud.Catalog
/-! 57b:9–11. The first flag marks the night and the second the time before the haste of the departure. The speaker is cited by abbreviation as Rabbi Akiva. A true flag marks a biblical limit. The reply to Abaye sets the two cases equal. -/
namespace Talmud.NightUntilHaste
open Catalog

def paragraph9 : List String := ["א\"ל", "ר\"ע", "והלא", "כבר", "נאמר", "ואכלתם", "אותו", "בחפזון", "עד", "שעת", "חפזון"]
def paragraph10 : List String := ["א\"כ", "מה", "ת\"ל", "בלילה", "הזה", "שיכול", "יהא", "ככל", "הקדשים", "הנאכלים", "ביום", "ת\"ל", "בלילה", "בלילה", "יהא", "נאכל", "ואינו", "נאכל", "ביום"]
def paragraph11 : List String := ["א\"ל", "אביי", "וממאי", "דרבי", "אלעזר", "ב\"ע", "ודאורייתא", "דלמא", "דרבנן", "ולהרחיק", "מן", "העבירה", "א\"כ", "מאי", "אלא", "עד", "חצות", "[אלא]", "כי", "התם", "מה", "התם", "דאורייתא", "אף", "כאן", "נמי", "דאוריית':"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mayEat (night beforeHaste : Bool) := night && beforeHaste
abbrev sameStatus (there here : Bool) := there == here

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 31).take 1 = ["אביי"]) else
  false

theorem textualCase (n h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 24).take 6 = ["בלילה", "יהא", "נאכל", "ואינו", "נאכל", "ביום"]) ∧
    (mayEat n h = true ↔ n = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 50).take 6 = ["מה", "התם", "דאורייתא", "אף", "כאן", "נמי"]) ∧
    (sameStatus true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NightUntilHaste
