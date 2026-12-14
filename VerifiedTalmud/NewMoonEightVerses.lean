import VerifiedTalmud.Catalog
/-! 21b:17–18. The opening passage has eight verses. The passage for Shabbat has two verses and the passage for the New Moon has five. -/
namespace Talmud.NewMoonEightVerses
open Catalog

def paragraph17 : List String := ["בראשי", "חדשים", "ובחולו", "של", "מועד", "קורין", "ארבעה", "וכו':", "בעא", "מיניה", "עולא", "בר", "רב", "מרבא", "פרשת", "ראש", "חודש", "כיצד", "קורין", "אותה", "(במדבר", "כח,", "ב)", "צו", "את", "בני", "ישראל", "ואמרת", "אליהם", "את", "קרבני", "לחמי", "דהויין", "תמניא", "פסוקי", "היכי", "נעביד"]
def paragraph18 : List String := ["ניקרי", "תרי", "תלתא", "תלתא", "פסוקין", "פשו", "להו", "תרי", "ואין", "משיירין", "בפרשה", "פחות", "משלשה", "פסוקין", "ניקרי", "ארבעה", "ארבעה", "פשו", "להו", "שבעה", "וביום", "השבת", "הויין", "תרי", "ובראשי", "חדשיכם", "הויין", "חמשה", "היכי", "נעביד", "ניקרי", "תרי", "מהא", "וחד", "מהנך"]

def words : List String := paragraph17 ++ paragraph18


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 1 = ["מרבא"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 3 = ["דהויין", "תמניא", "פסוקי"]) ∧
    (v = 8 → v - 3 - 3 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r s m : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 54).take 3 = ["פשו", "להו", "שבעה"] ∧
     (words.drop 59).take 2 = ["הויין", "תרי"] ∧
     (words.drop 63).take 2 = ["הויין", "חמשה"]) ∧
    (r = 7 → s = 2 → m = 5 → r = s + m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NewMoonEightVerses
