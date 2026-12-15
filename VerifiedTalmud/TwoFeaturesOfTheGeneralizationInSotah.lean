import VerifiedTalmud.Catalog
/-! 16a:8–9. Treat concentration and visibility as separate conditions in the first exposition. Follow the examples in the aligned text. The included case has both features, the two exclusions fail separate tests. -/
namespace Talmud.TwoFeaturesOfTheGeneralizationInSotah
open Catalog

def paragraph8 : List String := ["תנא", "ושייר", "ומאי", "שייר", "דהאי", "שייר", "שייר", "מצורע", "דתניא", "(ויקרא", "יד,", "ט)", "והיה", "ביום", "השביעי", "יגלח", "את", "כל", "שערו", "כלל", "את", "ראשו", "ואת", "זקנו", "ואת", "גבות", "עיניו", "פרט", "ואת", "כל", "שערו", "יגלח", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "פרט", "מפורש", "מקום", "כינוס", "שער", "ונראה", "אף", "כל", "מקום", "כינוס", "שער", "ונראה"]
def paragraph9 : List String := ["מה", "רבי", "רבי", "שיער", "הרגלים", "מאי", "מיעט", "מיעט", "דבית", "השחי", "ודכוליה", "גופיה"]

def words : List String := paragraph8 ++ paragraph9
abbrev included (clustered visible : Bool) := clustered && visible

theorem textualCase (c : Bool) :
    ((words.drop 43).take 13 = ["מה", "פרט", "מפורש", "מקום", "כינוס", "שער", "ונראה", "אף", "כל", "מקום", "כינוס", "שער", "ונראה"]) ∧
    (included c false = false ∧ included false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 56).take 12 = ["מה", "רבי", "רבי", "שיער", "הרגלים", "מאי", "מיעט", "מיעט", "דבית", "השחי", "ודכוליה", "גופיה"]) ∧
    (included true true = true ∧ included true false = included false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoFeaturesOfTheGeneralizationInSotah
