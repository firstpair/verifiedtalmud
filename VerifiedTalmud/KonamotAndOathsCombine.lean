import VerifiedTalmud.Catalog
/-! 22a:12–14. The first flag marks oaths, the second that each oath brings its own sin offering. For that reason oaths do not combine. Rav Pappa spoke of lashes; the baraita about combining speaks of an offering, which needs the value of a peruta. -/
namespace Talmud.KonamotAndOathsCombine
open Catalog

def paragraph12 : List String := ["דכוותה", "גבי", "שבועות", "דאמר", "שבועה", "שלא", "אוכל", "משתיהן", "אמאי", "אין", "מצטרפין", "אמר", "רב", "פנחס", "שאני", "שבועות", "מתוך", "שחלוקות", "לחטאות", "אין", "מצטרפות"]
def paragraph13 : List String := ["אי", "הכי", "ר'", "מאיר", "אומר", "קונמות", "כשבועות", "בשלמא", "שבועות", "הואיל", "וחלוקות", "לחטאות", "אלא", "קונמות", "אמאי", "לא", "איפוך", "רבי", "מאיר", "אומר", "שבועות", "כקונמות", "ולית", "ליה", "לדרב", "פנחס"]
def paragraph14 : List String := ["רבינא", "אמר", "כי", "קאמר", "רב", "פפא", "לענין", "מלקות", "כי", "תניא", "ההיא", "לענין", "קרבן", "דבעינן", "שוה", "פרוטה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev combine (oath separateSinOfferings : Bool) : Bool := !(oath && separateSinOfferings)

def inPassage (p : Person) : Bool :=
  if p = «rav-pinehas» then decide ((words.drop 11).take 3 = ["אמר", "רב", "פנחס"]) else
  if p = «rabbi-meir» then decide ((words.drop 38).take 3 = ["רבי", "מאיר", "אומר"]) else
  if p = «ravina-(i)» then decide ((words.drop 47).take 2 = ["רבינא", "אמר"]) else
  if p = «rav-pappa» then decide ((words.drop 50).take 3 = ["קאמר", "רב", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pinehas» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 7 = ["שאני", "שבועות", "מתוך", "שחלוקות", "לחטאות", "אין", "מצטרפות"]) ∧
    (combine true true = false ∧ combine false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-pinehas» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 49).take 6 = ["כי", "קאמר", "רב", "פפא", "לענין", "מלקות"]) ∧
    (combine o false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.KonamotAndOathsCombine
