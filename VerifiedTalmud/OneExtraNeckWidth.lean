import VerifiedTalmud.Catalog
/-! 31a:6–7. Assume equal neck widths and read the stated width as additional to both. The total then comes to three widths. One additional width is required beyond the first. For any positive width the total strictly exceeds a single width. -/
namespace Talmud.OneExtraNeckWidth
open Catalog

def paragraph6 : List String := ["תא", "שמע", "היה", "שוחט", "והתיז", "שני", "ראשין", "בבת", "אחת", "אם", "יש", "לסכין", "מלא", "צואר", "אחד", "כשר", "מאי", "מלא", "צואר", "אחד", "אילימא", "מלא", "צואר", "אחד", "ותו", "לא", "השתא", "בבהמה", "אחת", "בעינן", "מלא", "צואר", "וחוץ", "לצואר", "בשתי", "בהמות", "סגי", "להו", "כמלא", "צואר", "אחד", "אלא", "פשיטא", "מלא", "צואר", "חוץ", "לשני", "צוארין"]
def paragraph7 : List String := ["ש\"מ", "מלא", "צואר", "חוץ", "לצואר", "ש\"מ:"]

def words : List String := paragraph6 ++ paragraph7
def context31ap4 : List String := ["היה", "שוחט", "והתיז", "[וכו']:", "אמר", "רבי", "זירא", "מלא", "צואר", "וחוץ", "לצואר"]
def lengthNeeded (necks width : Nat) := necks * width + width
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context31ap4.drop 5).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 34).take 7 = ["בשתי", "בהמות", "סגי", "להו", "כמלא", "צואר", "אחד"] ∧
     (words.drop 43).take 5 = ["מלא", "צואר", "חוץ", "לשני", "צוארין"]) ∧
    (lengthNeeded 2 w = 3*w) := by
  refine ⟨by decide, ?_⟩
  unfold lengthNeeded
  omega

theorem consequence (w : Nat) (h : 0 < w) :
    (inPassage «rav-zera» = true ∧
     (words.drop 48).take 6 = ["ש\"מ", "מלא", "צואר", "חוץ", "לצואר", "ש\"מ:"]) ∧
    (lengthNeeded 1 w = 2*w ∧ w < lengthNeeded 1 w) := by
  refine ⟨by decide, ?_⟩
  unfold lengthNeeded
  omega

end Talmud.OneExtraNeckWidth
