import VerifiedTalmud.Catalog
/-! 126b:4–8. Fix an attempted redistribution otherwise described as inheritance. Test all three possible placements of gift language. Contrast knowing waiver in the betrothal example with its absence in the inheritance case. Test this ground alone. -/
namespace Talmud.GiftsAndWaiverInUnequalInheritance
open Catalog

def paragraph4 : List String := ["מתני׳", "האומר", "איש", "פלוני", "בני", "בכור", "לא", "יטול", "פי", "שנים", "איש", "פלוני", "בני", "לא", "יירש", "עם", "אחיו", "לא", "אמר", "כלום", "שהתנה", "על", "מה", "שכתוב", "בתורה"]
def paragraph5 : List String := ["המחלק", "נכסיו", "על", "פיו", "ריבה", "לאחד", "ומיעט", "לאחד", "והשוה", "להן", "את", "הבכור", "דבריו", "קיימין", "ואם", "אמר", "משום", "ירושה", "לא", "אמר", "כלום", "כתב", "בין", "בתחלה", "בין", "באמצע", "בין", "בסוף", "משום", "מתנה", "דבריו", "קיימין:"]
def paragraph6 : List String := ["גמ׳", "לימא", "מתניתין", "דלא", "כר'", "יהודה", "דאי", "ר'", "יהודה", "האמר", "בדבר", "של", "ממון", "תנאו", "קיים"]
def paragraph7 : List String := ["דתניא", "האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "על", "מנת", "שאין", "ליך", "עלי", "שאר", "כסות", "ועונה", "הרי", "זו", "מקודשת", "ותנאו", "בטל", "דברי", "ר'", "מאיר", "ר'", "יהודה", "אומר", "בדבר", "של", "ממון", "תנאו", "קיים"]
def paragraph8 : List String := ["אפי'", "תימא", "ר'", "יהודה", "התם", "ידעה", "וקא", "מחלה", "הכא", "לא", "קא", "מחיל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev giftLanguage (start middle finish : Bool) := start || middle || finish
abbrev waiverGround (financial knowingWaiver : Bool) := financial && knowingWaiver

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 62).take 1 = ["יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 94).take 1 = ["מאיר"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 39).take 7 = ["ואם", "אמר", "משום", "ירושה", "לא", "אמר", "כלום"] ∧
     (words.drop 46).take 11 = ["כתב", "בין", "בתחלה", "בין", "באמצע", "בין", "בסוף", "משום", "מתנה", "דבריו", "קיימין:"]) ∧
    (giftLanguage a b c = false ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 92).take 11 = ["דברי", "ר'", "מאיר", "ר'", "יהודה", "אומר", "בדבר", "של", "ממון", "תנאו", "קיים"] ∧
     (words.drop 107).take 8 = ["התם", "ידעה", "וקא", "מחלה", "הכא", "לא", "קא", "מחיל"]) ∧
    (waiverGround f true ≠ waiverGround f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GiftsAndWaiverInUnequalInheritance
