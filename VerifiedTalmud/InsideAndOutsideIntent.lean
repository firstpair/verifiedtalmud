import VerifiedTalmud.Catalog
/-! 14a:9–10. Record the attribution stated in the baraita cited by Rav Ashi. The flags give the place of the thought and the place of the rite intended. A mismatch does not create piggul. -/
namespace Talmud.InsideAndOutsideIntent
open Catalog

def paragraph9 : List String := ["ועוד", "הא", "אמר", "רב", "אשי", "ת\"ש", "רבי", "אומר", "משום", "רבי", "יוסי", "פיגל", "בדבר", "הנעשה", "בחוץ", "פיגל", "בדבר", "הנעשה", "בפנים", "לא", "פיגל"]
def paragraph10 : List String := ["כיצד", "היה", "עומד", "בחוץ", "ואמר", "הריני", "שוחט", "ע\"מ", "להזות", "מדמו", "למחר", "לא", "פיגל", "שמחשבה", "בחוץ", "בדבר", "הנעשה", "בפנים", "היה", "עומד", "בפנים", "ואמר", "הריני", "מזה", "ע\"מ", "להקטיר", "אימורין", "למחר", "ולשפוך", "שיריים", "למחר", "לא", "פיגל", "שמחשבה", "בפנים", "בדבר", "הנעשה", "בחוץ"]

def words : List String := paragraph9 ++ paragraph10
abbrev citedFrom (p : Person) : Option Person := if p = «rabi» then some «rabbi-yose-b-chalafta» else none
abbrev piggul (thoughtOutside actOutside : Bool) := thoughtOutside == actOutside

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["רב", "אשי"]) else
  if p = «rabi» then decide ((words.drop 6).take 2 = ["רבי", "אומר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 1 = ["יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 5 = ["רבי", "אומר", "משום", "רבי", "יוסי"]) ∧
    (citedFrom «rabi» = some «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 5 = ["שמחשבה", "בחוץ", "בדבר", "הנעשה", "בפנים"]) ∧
    (piggul t a = false ↔ t ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

end Talmud.InsideAndOutsideIntent
