import VerifiedTalmud.Catalog
/-! 8b:17–18. The flag says the leprosy had been confirmed. Only the leper purified after confirmed leprosy must shave and bring birds: two rites. One purified after quarantine brings neither. The verse speaks of leprosy that is healed. Confirmed leprosy ends with healing; quarantined leprosy ends with the passing of days, so the rites do not apply to it. -/
namespace Talmud.ShavingAndBirdsOnlyForConfirmedLeper
open Catalog

def paragraph17 : List String := ["אי", "הכי", "תגלחת", "וצפרים", "מ\"ט", "לא", "דקתני", "אין", "בין", "טהור", "מתוך", "הסגר", "לטהור", "מתוך", "החלט", "אלא", "תגלחת", "וצפרים"]
def paragraph18 : List String := ["אמר", "אביי", "אמר", "קרא", "(ויקרא", "יד,", "ג)", "ויצא", "הכהן", "אל", "מחוץ", "למחנה", "והנה", "נרפא", "נגע", "הצרעת", "מי", "שצרעתו", "תלויה", "ברפואות", "יצא", "זה", "שאין", "צרעתו", "תלויה", "ברפואות", "אלא", "בימים:"]

def words : List String := paragraph17 ++ paragraph18
abbrev dependsOnHealing (confirmed : Bool) : Bool := confirmed
abbrev purificationRites (confirmed : Bool) : Nat := if dependsOnHealing confirmed then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 11 = ["אין", "בין", "טהור", "מתוך", "הסגר", "לטהור", "מתוך", "החלט", "אלא", "תגלחת", "וצפרים"]) ∧
    (purificationRites true = 2 ∧ purificationRites false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 34).take 10 = ["מי", "שצרעתו", "תלויה", "ברפואות", "יצא", "זה", "שאין", "צרעתו", "תלויה", "ברפואות"]) ∧
    (dependsOnHealing true = true ∧ dependsOnHealing false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShavingAndBirdsOnlyForConfirmedLeper
