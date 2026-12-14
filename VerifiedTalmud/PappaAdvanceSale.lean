import VerifiedTalmud.Catalog
/-! 65a:12–15. The flags record that the beer would spoil and that the seller needs the money. Rav Pappa denies both of his own case. Rav Ḥama gives a different reason for his own sales. This theorem only records how Rav Pappa’s two conditions can fail. -/
namespace Talmud.PappaAdvanceSale
open Catalog

def paragraph12 : List String := ["אמר", "רב", "פפא", "טרשא", "דידי", "שרי", "מאי", "טעמא", "שכראי", "לא", "פסיד", "זוזי", "לא", "צריכנא", "אנא", "הוא", "דקא", "עבידנא", "מילתא", "גבי", "לוקח"]
def paragraph13 : List String := ["אמר", "ליה", "רב", "ששת", "בריה", "דרב", "אידי", "לרב", "פפא", "מאי", "חזי", "מר", "דקא", "אזלת", "בתר", "דידך", "זיל", "בתר", "דידהו", "דאילו", "הוו", "להו", "זוזי", "הוו", "שקלי", "כי", "השתא", "השתא", "דלית", "להו", "זוזי", "שקלי", "כיוקרא", "דלקמיה"]
def paragraph14 : List String := ["א\"ר", "חמא", "טרשא", "דידי", "ודאי", "שרי"]
def paragraph15 : List String := ["מאי", "טעמא", "ניחא", "להו", "דליקו", "ברשותי", "דכל", "היכא", "דקא", "אזלי", "שבקי", "להו", "מכסא", "ונקוט", "להו", "שוקא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev permitted (spoils needsCash : Bool) := !spoils && !needsCash

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rav-sheshet-b-rav-idi» then decide ((words.drop 24).take 4 = ["ששת", "בריה", "דרב", "אידי"]) else
  if p = «rav-hama» then decide ((words.drop 56).take 1 = ["חמא"]) else
  false

theorem textualCase (s n : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 3).take 3 = ["טרשא", "דידי", "שרי"] ∧
     (words.drop 8).take 6 = ["שכראי", "לא", "פסיד", "זוזי", "לא", "צריכנא"]) ∧
    (permitted s n = true ↔ s = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

theorem consequence (s n : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 57).take 4 = ["טרשא", "דידי", "ודאי", "שרי"] ∧
     (words.drop 63).take 4 = ["ניחא", "להו", "דליקו", "ברשותי"]) ∧
    (permitted s n = false ↔ s = true ∨ n = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

end Talmud.PappaAdvanceSale
