import VerifiedTalmud.Catalog
/-! 108a:1. Rabbi Nehemya’s statement starts at 107b. In the Sages’ answer distinguish standing in judgment among the wicked from standing among the righteous. Take the first clause about the flood as excluding judgment altogether. In a two-congregation model the second has that effect for Sodom only if the remaining possibility is also excluded. -/
namespace Talmud.TwoCongregationsAndTheJudgmentOfSodom
open Catalog

def words : List String := ["רשעים", "במשפט", "וחטאים", "בעדת", "צדיקים", "על", "כן", "לא", "יקומו", "רשעים", "במשפט", "זה", "דור", "המבול", "וחטאים", "בעדת", "צדיקים", "אלו", "אנשי", "סדום", "אמרו", "לו", "אינם", "עומדין", "בעדת", "צדיקים", "אבל", "עומדין", "בעדת", "רשעים"]

abbrev stands1542 (righteous wicked : Bool) := righteous || wicked
def inPassage (p : Person) : Bool := [«rabbi-nehemiyah»].contains p

theorem textualCase (w : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 14).take 6 = ["וחטאים", "בעדת", "צדיקים", "אלו", "אנשי", "סדום"] ∧
     (words.drop 22).take 8 = ["אינם", "עומדין", "בעדת", "צדיקים", "אבל", "עומדין", "בעדת", "רשעים"]) ∧
    (stands1542 false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 7).take 7 = ["לא", "יקומו", "רשעים", "במשפט", "זה", "דור", "המבול"] ∧
     (words.drop 14).take 6 = ["וחטאים", "בעדת", "צדיקים", "אלו", "אנשי", "סדום"]) ∧
    (stands1542 false w = stands1542 false false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoCongregationsAndTheJudgmentOfSodom
