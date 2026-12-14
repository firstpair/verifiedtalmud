import VerifiedTalmud.Catalog
/-! 97b:11–13. In dough yes, in a pot no, because of its broth; the flags mark each. The barrel is secondary to the water it holds, as the bed to the living person carried on it; the flags mark the secondary item and that it carries the primary. -/
namespace Talmud.WaterInThePotAndTheBarrelAnnulled
open Catalog

def paragraph11 : List String := ["אימר", "דשמעת", "ליה", "לר'", "יהודה", "היכא", "דבליען", "בעיסה", "היכא", "דאיתנהו", "בעינייהו", "מי", "שמעת", "ליה", "השתא", "בקדירה", "אמר", "רבי", "יהודה", "לא", "בטלי", "בעינייהו", "בטלי", "דתניא", "רבי", "יהודה", "אומר", "מים", "ומלח", "בטלין", "בעיסה", "ואין", "בטלין", "בקדירה", "מפני", "רוטבה"]
def paragraph12 : List String := ["אלא", "אמר", "רבא", "הכא", "בחבית", "שקנתה", "שביתה", "ומים", "שלא", "קנו", "שביתה", "עסקינן", "דבטלה", "חבית", "לגבי", "מים"]
def paragraph13 : List String := ["כדתנן", "המוציא", "החי", "במטה", "פטור", "אף", "על", "המטה", "מפני", "שהמטה", "טפילה", "לו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev waterAnnulled (inDough : Bool) (inPot : Bool) := inDough && !inPot
abbrev followsPrimary (secondary carriesPrimary : Bool) := secondary && carriesPrimary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 3 = ["יהודה", "אומר", "מים"]) else
  if p = «rava» then decide ((words.drop 36).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 7 = ["מים", "ומלח", "בטלין", "בעיסה", "ואין", "בטלין", "בקדירה"]) ∧
    (waterAnnulled true false = true ∧ waterAnnulled d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 48).take 4 = ["דבטלה", "חבית", "לגבי", "מים"]) ∧
    (followsPrimary true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WaterInThePotAndTheBarrelAnnulled
