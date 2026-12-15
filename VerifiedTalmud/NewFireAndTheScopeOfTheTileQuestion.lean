import VerifiedTalmud.Catalog
/-! 33b:11–12. The first paragraph ends with the explanation concerning production of fire on the Festival. Rabbah bar bar Hana reports Rabbi Yohanan’s restriction to new tiles. The paragraph ends at the opening word of the reason, so the fire explanation is not imported here. -/
namespace Talmud.NewFireAndTheScopeOfTheTileQuestion
open Catalog

def paragraph11 : List String := ["אין", "מוציאין", "את", "האור", "וכו':", "מ\"ט", "משום", "דקא", "מוליד", "ביום", "טוב:"]
def paragraph12 : List String := ["ואין", "מלבנין", "את", "הרעפים:", "מאי", "קא", "עביד", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הכא", "ברעפים", "חדשים", "עסקינן", "מפני"]

def words : List String := paragraph11 ++ paragraph12
abbrev after77 (p : List String) (w : String) := p.drop (p.idxOf w + 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 19).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["אין", "מוציאין", "את", "האור", "וכו':"] ∧
     (words.drop 6).take 5 = ["משום", "דקא", "מוליד", "ביום", "טוב:"]) ∧
    (after77 paragraph11 "משום" = ["דקא","מוליד","ביום","טוב:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 7 = ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן"] ∧
     (words.drop 25).take 5 = ["הכא", "ברעפים", "חדשים", "עסקינן", "מפני"]) ∧
    (after77 paragraph12 "יוחנן" = ["הכא","ברעפים","חדשים","עסקינן","מפני"] ∧ paragraph12.count "מוליד" = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewFireAndTheScopeOfTheTileQuestion
