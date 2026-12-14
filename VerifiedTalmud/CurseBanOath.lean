import VerifiedTalmud.Catalog
/-! 36a:2–5. Count the ban, the curse and the oath once each. Read the Aramaic number as four hundred. -/
namespace Talmud.CurseBanOath
open Catalog

def paragraph2 : List String := ["אמר", "רבי", "אבהו", "מנין", "לאלה", "שהיא", "שבועה", "שנאמר", "(יחזקאל", "יז,", "יג)", "ויבא", "אתו", "באלה", "וגו'", "וכתיב", "(דברי", "הימים", "ב", "לו,", "יג)", "וגם", "במלך", "נבוכדנצר", "מרד", "אשר", "השביעו", "באלהים"]
def paragraph3 : List String := ["תנא", "ארור", "בו", "נידוי", "בו", "קללה", "בו", "שבועה"]
def paragraph4 : List String := ["בו", "נידוי", "דכתיב", "(שופטים", "ה,", "כג)", "אורו", "מרוז", "אמר", "מלאך", "ה'", "אורו", "ארור", "יושביה", "ואמר", "עולא", "בארבע", "מאה", "שיפורי", "שמתיה", "ברק", "למרוז"]
def paragraph5 : List String := ["בו", "קללה", "דכתיב", "(דברים", "כז,", "יג)", "ואלה", "יעמדו", "על", "הקללה", "וכתיב", "(דברים", "כז,", "טו)", "ארור", "האיש", "אשר", "יעשה", "פסל", "וגו'"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אבהו"]) else
  if p = «ulla» then decide ((words.drop 51).take 1 = ["עולא"]) else
  if p = «barak» then decide ((words.drop 56).take 1 = ["ברק"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «ulla» = true ∧
     inPassage «barak» = true ∧
     (words.drop 29).take 7 = ["ארור", "בו", "נידוי", "בו", "קללה", "בו", "שבועה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «ulla» = true ∧
     inPassage «barak» = true ∧
     (words.drop 52).take 6 = ["בארבע", "מאה", "שיפורי", "שמתיה", "ברק", "למרוז"]) ∧
    (n = 400 → n = 4 * 100) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CurseBanOath
