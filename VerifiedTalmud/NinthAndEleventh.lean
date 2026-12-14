import VerifiedTalmud.Catalog
/-! 59b:2–3. Count one before and one after. The eleventh is sanctified only if the name of tenth was removed from the tenth; the ninth, whose sanctity is lesser, even without that. -/
namespace Talmud.NinthAndEleventh
open Catalog

def paragraph2 : List String := ["ומה", "אחד", "עשר", "שהוא", "עושה", "קדושה", "ליקרב", "אינו", "קדוש", "אלא", "א\"כ", "נעקר", "שם", "עשירי", "הימנו", "תשיעי", "שאין", "עושה", "קדושה", "ליקרב", "אינו", "דין", "שאם", "נעקר", "שם", "עשירי", "הימנו", "אין", "אי", "לא", "לא"]
def paragraph3 : List String := ["היא", "הנותנת", "אחד", "עשר", "שהוא", "עושה", "קדושה", "ליקרב", "אי", "נעקר", "שם", "עשירי", "הימנו", "אין", "אי", "לא", "לא", "תשיעי", "שאינו", "עושה", "קדושה", "ליקרב", "אע\"ג", "דלא", "נעקר", "שם", "עשירי", "הימנו"]

def words : List String := paragraph2 ++ paragraph3
abbrev sanctified (eleventh nameOfTenthRemoved : Bool) := if eleventh then nameOfTenthRemoved else true

theorem textualCase (tenth : Nat) :
    ((words.drop 1).take 6 = ["אחד", "עשר", "שהוא", "עושה", "קדושה", "ליקרב"]) ∧
    (tenth = 10 → tenth + 1 = 11 ∧ tenth - 1 = 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    ((words.drop 31).take 2 = ["היא", "הנותנת"]) ∧
    (sanctified true false = false ∧ sanctified false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NinthAndEleventh
