import VerifiedTalmud.Catalog
/-! 13a:11–14. His rule permits refusal of the levirate betrothal and excludes refusal of the bare bond. Rami bar Yeḥezkel distinguishes refusal before and after the bond arises. Once she appeared to be the rival of his daughter, the exclusion can persist under either view of refusal. -/
namespace Talmud.RefusalAndTheRivalWife
open Catalog

def paragraph11 : List String := ["וכל", "שיכולה", "למאן:", "ותמאן", "השתא", "ותתייבם", "לימא", "מסייעא", "ליה", "לרבי", "אושעיא"]
def paragraph12 : List String := ["דא\"ר", "אושעיא", "ממאנת", "למאמרו", "ואינה", "ממאנת", "לזיקתו"]
def paragraph13 : List String := ["לא", "צרת", "ערוה", "שאני", "דתני", "רמי", "בר", "יחזקאל", "מיאנה", "בבעל", "מותרת", "לאביו", "מיאנה", "ביבם", "אסורה", "לאביו"]
def paragraph14 : List String := ["אלמא", "משעת", "נפילה", "נראית", "ככלתו", "הכא", "נמי", "משעת", "נפילה", "נראית", "כצרת", "בתו:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev refusal247 (betrothal bondAllowed : Bool) := betrothal || bondAllowed
abbrev permit247 (refused appeared : Bool) := refused && !appeared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 9).take 2 = ["לרבי", "אושעיא"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 23).take 3 = ["רמי", "בר", "יחזקאל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 6).take 5 = ["לימא", "מסייעא", "ליה", "לרבי", "אושעיא"] ∧
     (words.drop 13).take 5 = ["ממאנת", "למאמרו", "ואינה", "ממאנת", "לזיקתו"]) ∧
    (refusal247 m false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 26).take 8 = ["מיאנה", "בבעל", "מותרת", "לאביו", "מיאנה", "ביבם", "אסורה", "לאביו"] ∧
     (words.drop 41).take 5 = ["משעת", "נפילה", "נראית", "כצרת", "בתו:"]) ∧
    (permit247 (refusal247 false b) true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RefusalAndTheRivalWife
