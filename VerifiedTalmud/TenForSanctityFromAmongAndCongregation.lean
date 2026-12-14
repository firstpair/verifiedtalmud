import VerifiedTalmud.Catalog
/-! 21b:4–5. No matter of sanctity is said with fewer than ten. Rav Adda bar Ahava is not named because the catalog has two of that name. Twelve spies were sent; Joshua and Caleb are excluded. -/
namespace Talmud.TenForSanctityFromAmongAndCongregation
open Catalog

def paragraph4 : List String := ["וכן", "אמר", "רב", "אדא", "בר", "אהבה", "מנין", "שאין", "היחיד", "אומר", "קדושה", "שנאמר", "(ויקרא", "כב,", "לב)", "ונקדשתי", "בתוך", "בני", "ישראל", "כל", "דבר", "שבקדושה", "לא", "יהא", "פחות", "מעשרה"]
def paragraph5 : List String := ["מאי", "משמע", "דתני", "רבנאי", "אחוה", "דרבי", "חייא", "בר", "אבא", "אתיא", "תוך", "תוך", "כתיב", "הכא", "ונקדשתי", "בתוך", "בני", "ישראל", "וכתיב", "התם", "(במדבר", "טז,", "כא)", "הבדלו", "מתוך", "העדה", "הזאת", "מה", "להלן", "עשרה", "אף", "כאן", "עשרה"]

def words : List String := paragraph4 ++ paragraph5
abbrev saysKedusha (count : Nat) : Bool := decide (10 ≤ count)

def inPassage (p : Person) : Bool :=
  if p = «ravnai» then decide ((words.drop 28).take 2 = ["דתני", "רבנאי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 32).take 4 = ["חייא", "בר", "אבא", "אתיא"]) else
  false

theorem textualCase  :
    (inPassage «ravnai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 19).take 7 = ["כל", "דבר", "שבקדושה", "לא", "יהא", "פחות", "מעשרה"]) ∧
    (saysKedusha 1 = false ∧ saysKedusha 10 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (spies faithful : Nat) :
    (inPassage «ravnai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 53).take 6 = ["מה", "להלן", "עשרה", "אף", "כאן", "עשרה"]) ∧
    (spies = 12 → faithful = 2 → spies - faithful = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenForSanctityFromAmongAndCongregation
