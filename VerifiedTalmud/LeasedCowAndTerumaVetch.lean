import VerifiedTalmud.Catalog
/-! 15a:8–9. The first flag marks a priest as the renter, the second a priest as the owner. Only the owner’s status counts: an Israelite renting a priest’s cow may feed it teruma vetch, and a priest renting an Israelite’s may not, even though he feeds it. The list holds the decrees. Leasing does not transfer ownership, so the prohibition rests on three decrees: leasing, lending and testing. -/
namespace Talmud.LeasedCowAndTerumaVetch
open Catalog

def paragraph8 : List String := ["מתקיף", "לה", "רב", "יצחק", "ברי'", "דרב", "משרשיא", "ושכירות", "מי", "קניא", "והא", "תנן", "ישראל", "ששכר", "פרה", "מכהן", "יאכילנה", "כרשיני", "תרומה", "וכהן", "ששכר", "פרה", "מישראל", "אע\"פ", "שמזונותיה", "עליו", "לא", "יאכילנה", "כרשיני", "תרומה"]
def paragraph9 : List String := ["ואי", "ס\"ד", "שכירות", "קניא", "אמאי", "לא", "יאכילנה", "פרה", "דידיה", "היא", "אלא", "ש\"מ", "שכירות", "לא", "קניא", "והשתא", "דאמרת", "שכירו'", "לא", "קניא", "גזירה", "משום", "שכירות", "וגזירה", "משום", "שאלה", "וגזירה", "משום", "נסיוני"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayFeedTeruma (renterPriest ownerPriest : Bool) := ownerPriest
abbrev decrees : List String := ["leasing", "lending", "testing"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-mesharshiyya» then decide ((words.drop 5).take 3 = ["דרב", "משרשיא", "ושכירות"]) else
  false

theorem textualCase (r o : Bool) :
    (inPassage «rav-yitzhak-b-rav-mesharshiyya» = true ∧
     (words.drop 12).take 7 = ["ישראל", "ששכר", "פרה", "מכהן", "יאכילנה", "כרשיני", "תרומה"]) ∧
    (mayFeedTeruma false true = true ∧ mayFeedTeruma true false = false ∧ mayFeedTeruma r o = o) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-rav-mesharshiyya» = true ∧
     (words.drop 50).take 9 = ["גזירה", "משום", "שכירות", "וגזירה", "משום", "שאלה", "וגזירה", "משום", "נסיוני"]) ∧
    (decrees.length = 3 ∧ "testing" ∈ decrees) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeasedCowAndTerumaVetch
