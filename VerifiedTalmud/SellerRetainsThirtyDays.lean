import VerifiedTalmud.Catalog
/-! 90a:4–5. That the slave serve him thirty days after the sale. The first owner, since the slave is under him: Rabbi Meir holds that ownership of the produce is like ownership of the body. ר"מ is Rabbi Meir. -/
namespace Talmud.SellerRetainsThirtyDays
open Catalog

def paragraph4 : List String := ["ובפלוגתא", "דהני", "תנאי", "דתניא", "המוכר", "עבדו", "לאחר", "ופסק", "עמו", "על", "מנת", "שישמשנו", "שלשים", "יום"]
def paragraph5 : List String := ["ר\"מ", "אומר", "ראשון", "ישנו", "בדין", "יום", "או", "יומים", "מפני", "שהוא", "תחתיו", "קסבר", "קנין", "פירות", "כקנין", "הגוף", "דמי"]

def words : List String := paragraph4 ++ paragraph5
abbrev serviceDays : Nat := 30
abbrev subjectToDayOrTwo (sellerRetainsUse produceLikeBody : Bool) : Bool := sellerRetainsUse && produceLikeBody

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 2 = ["ר\"מ", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 5 = ["על", "מנת", "שישמשנו", "שלשים", "יום"]) ∧
    (serviceDays = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 6 = ["ראשון", "ישנו", "בדין", "יום", "או", "יומים"]) ∧
    (subjectToDayOrTwo true true = true ∧ subjectToDayOrTwo s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SellerRetainsThirtyDays
