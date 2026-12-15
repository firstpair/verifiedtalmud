import VerifiedTalmud.Catalog
/-! 15a:11–14. Compare bringing them in by wearing them in the two circumstances of the discussion. Do not substitute a presumption about thieves for actual safekeeping. -/
namespace Talmud.SafekeepingOfFoundPhylacteries
open Catalog

def paragraph11 : List String := ["לא", "קשיא", "הא", "דמנטרא", "הא", "דלא", "מנטרא"]
def paragraph12 : List String := ["אי", "דלא", "מנטרא", "מאי", "איריא", "בראשו", "אפילו", "מחתן", "בארעא", "נמי", "דהא", "תנן", "המוצא", "תפלין", "מכניסן", "זוג", "זוג"]
def paragraph13 : List String := ["לא", "קשיא", "הא", "דמנטרא", "מחמת", "גנבי", "ומחמת", "כלבי", "הא", "דמנטרא", "מחמת", "כלבי", "ולא", "מנטרא", "מחמת", "גנבי"]
def paragraph14 : List String := ["מהו", "דתימא", "רוב", "לסטים", "ישראל", "נינהו", "ולא", "מזלזלי", "בהו", "קמ\"ל:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev securePlace (dogsExcluded thievesExcluded : Bool) := dogsExcluded && thievesExcluded
abbrev bringIn (alreadyWorn safe : Bool) := alreadyWorn || !safe

theorem textualCase (s : Bool) :
    ((words.drop 13).take 4 = ["אפילו", "מחתן", "בארעא", "נמי"] ∧
     (words.drop 19).take 5 = ["המוצא", "תפלין", "מכניסן", "זוג", "זוג"]) ∧
    (bringIn true s ≠ bringIn false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    ((words.drop 33).take 7 = ["דמנטרא", "מחמת", "כלבי", "ולא", "מנטרא", "מחמת", "גנבי"] ∧
     (words.drop 46).take 4 = ["ולא", "מזלזלי", "בהו", "קמ\"ל:"]) ∧
    (bringIn false (securePlace true t) = !t ∧ bringIn false (securePlace false t) = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SafekeepingOfFoundPhylacteries
