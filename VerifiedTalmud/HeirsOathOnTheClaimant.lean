import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 88b:8–9. The first flag selects that view, the second records that she claims her marriage settlement. Its tanna is named only by an abbreviation. The first flag takes the side of Abba Shaul ben Imma Miriam, the second records the husband’s written exemption. On his side she swears even so. -/
namespace Talmud.HeirsOathOnTheClaimant
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "אביי", "אהא", "כתב", "לה", "נדר", "ושבועה", "אין", "לי", "עליך", "אינו", "יכול", "להשביעה", "כו'", "נדר", "ושבועה", "אין", "לי", "ולא", "ליורשי", "ולא", "לבאים", "ברשותי", "עליך", "ועל", "יורשיך", "ועל", "הבאין", "ברשותך", "אין", "יכול", "להשביעה", "לא", "הוא", "ולא", "יורשיו", "ולא", "הבאין", "ברשותו", "לא", "היא", "ולא", "יורשיה", "ולא", "הבאין", "ברשותה", "ואתא", "ר\"ש", "למימר", "כל", "זמן", "שתובעת", "כתובתה", "יורשין", "משביעין", "אותה"]
def paragraph9 : List String := ["וקמיפלגי", "בפלוגתא", "דאבא", "שאול", "בן", "אימא", "מרים", "ורבנן", "ר\"ש", "כאבא", "שאול", "ורבנן", "כרבנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev heirsImposeOath (firstView claimsSettlement : Bool) := firstView && claimsSettlement
abbrev oathDespiteExemption (abbaShaulSide exempted : Bool) := abbaShaulSide || !exempted

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["אמר", "אביי", "אהא"]) else
  if p = «abba-shaul-b-imma-miriam» then decide ((words.drop 59).take 5 = ["דאבא", "שאול", "בן", "אימא", "מרים"]) else
  false

theorem textualCase (v c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «abba-shaul-b-imma-miriam» = true ∧
     (words.drop 50).take 7 = ["כל", "זמן", "שתובעת", "כתובתה", "יורשין", "משביעין", "אותה"]) ∧
    (heirsImposeOath v c = true ↔ (v = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «abba-shaul-b-imma-miriam» = true ∧
     (words.drop 58).take 7 = ["בפלוגתא", "דאבא", "שאול", "בן", "אימא", "מרים", "ורבנן"]) ∧
    (oathDespiteExemption s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HeirsOathOnTheClaimant
