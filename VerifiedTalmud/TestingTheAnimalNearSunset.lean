import VerifiedTalmud.Catalog
/-! 15a:5–6. The first flag marks a sale close to sunset on Shabbat eve, the second that the seller calls the animal while the buyer tests it. The animal then walks at his voice and he is driving his animal on Shabbat. The first flag marks that a lease acquires the house, the second that the gentile brings an idol into it. If a lease acquired it, the idol would enter the gentile’s own house and there would be no reason to forbid it; the mishna forbids it. -/
namespace Talmud.TestingTheAnimalNearSunset
open Catalog

def paragraph5 : List String := ["אלא", "אמר", "רמי", "בריה", "דר'", "ייבא", "גזירה", "משום", "נסיוני", "דזמנין", "דזבנה", "לה", "ניהליה", "סמוך", "לשקיע'", "החמה", "דמעלי", "שבתא", "וא\"ל", "תא", "נסייה", "ניהליה", "ושמעה", "ליה", "לקליה", "ואזלא", "מחמתיה", "וניחא", "ליה", "דתיזל", "והוה", "ליה", "מחמר", "אחר", "בהמתו", "בשבת", "והמחמר", "אחר", "בהמתו", "בשבת", "חייב", "חטאת"]
def paragraph6 : List String := ["מתקיף", "לה", "רב", "שישא", "בריה", "דרב", "אידי", "ושכירות", "מי", "קניא", "והתנן", "אף", "במקום", "שאמרו", "להשכיר", "לא", "לבית", "דירה", "אמרו", "מפני", "שמכניס", "לתוכו", "עבודת", "כוכבים", "ואי", "ס\"ד", "שכירות", "קניא", "האי", "כי", "קא", "מעייל", "לביתי'", "קא", "מעייל"]

def words : List String := paragraph5 ++ paragraph6
abbrev drivesOnShabbat (soldNearSunset ownerCalls : Bool) : Bool := soldNearSunset && ownerCalls
abbrev forbiddenToLeaseHouse (leaseAcquires idolBrought : Bool) : Bool := idolBrought && !leaseAcquires

def inPassage (p : Person) : Bool :=
  if p = «the-babylonian-rebbi-immi» then decide ((words.drop 2).take 4 = ["רמי", "בריה", "דר'", "ייבא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 44).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «the-babylonian-rebbi-immi» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 6).take 3 = ["גזירה", "משום", "נסיוני"]) ∧
    (drivesOnShabbat true c = c ∧ drivesOnShabbat false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «the-babylonian-rebbi-immi» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 61).take 5 = ["מפני", "שמכניס", "לתוכו", "עבודת", "כוכבים"]) ∧
    (forbiddenToLeaseHouse true i = false ∧ forbiddenToLeaseHouse false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TestingTheAnimalNearSunset
