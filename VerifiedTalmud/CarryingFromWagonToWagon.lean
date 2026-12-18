import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49b:11–13. The flags mark a counterpart in the Tabernacle work and the act being a labor. They sowed, so you may not sow; they reaped, so you may not reap. Carrying between two private domains is not itself a labor. The wagons stood side by side in the public domain, so the case is passing through it. The flags mark the two ends being private and passing through the public domain. -/
namespace Talmud.CarryingFromWagonToWagon
open Catalog

def paragraph11 : List String := ["תניא", "כמאן", "דאמר", "כנגד", "עבודות", "המשכן", "דתניא", "אין", "חייבין", "אלא", "על", "מלאכה", "שכיוצא", "בה", "היתה", "במשכן", "הם", "זרעו", "ואתם", "לא", "תזרעו", "הם", "קצרו", "ואתם", "לא", "תקצרו"]
def paragraph12 : List String := ["הם", "העלו", "את", "הקרשים", "מקרקע", "לעגלה", "ואתם", "לא", "תכניסו", "מרה\"ר", "לרה\"י", "הם", "הורידו", "את", "הקרשים", "מעגלה", "לקרקע", "ואתם", "לא", "תוציאו", "מרה\"י", "לרה\"ר", "הם", "הוציאו", "מעגלה", "לעגלה", "ואתם", "לא", "תוציאו", "מרה\"י", "לרה\"י"]
def paragraph13 : List String := ["מרה\"י", "לרשות", "היחיד", "מאי", "קא", "עביד", "אביי", "ורבא", "דאמרי", "תרווייהו", "ואיתימא", "רב", "אדא", "בר", "אהבה", "מרשות", "היחיד", "לרה\"י", "דרך", "רשות", "הרבים:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev liableAsLabor (tabernacleCounterpart isWork : Bool) := tabernacleCounterpart && isWork
abbrev liableForCarrying (fromPrivate toPrivate viaPublic : Bool) := fromPrivate && toPrivate && viaPublic

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 63).take 3 = ["אביי", "ורבא", "דאמרי"]) else
  if p = «rava» then decide ((words.drop 64).take 3 = ["ורבא", "דאמרי", "תרווייהו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph13.drop 11).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (c w : Bool) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 9 = ["אין", "חייבין", "אלא", "על", "מלאכה", "שכיוצא", "בה", "היתה", "במשכן"]) ∧
    (liableAsLabor c w = true ↔ c = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

theorem consequence (p : Bool) :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 72).take 5 = ["מרשות", "היחיד", "לרה\"י", "דרך", "רשות"]) ∧
    (liableForCarrying true true p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CarryingFromWagonToWagon
