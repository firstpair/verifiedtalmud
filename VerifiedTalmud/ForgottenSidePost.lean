import VerifiedTalmud.Catalog
/-! 10a:4–6. Rav Yosef did not hear this. The flag says whether it is even inside. Either way it would be pointless otherwise. -/
namespace Talmud.ForgottenSidePost
open Catalog

def paragraph4 : List String := ["ממה", "נפשך", "אי", "למשרייה", "לגדולה", "קאתי", "בעשר", "ושני", "טפחים", "סגיא", "ואי", "למיסרה", "לקטנה", "קאתי", "לאשמועינן", "דמפלגי", "טובא"]
def paragraph5 : List String := ["אלא", "לאו", "ש\"מ", "נראה", "מבחוץ", "ושוה", "מבפנים", "אינו", "נידון", "משום", "לחי", "ש\"מ"]
def paragraph6 : List String := ["א\"ר", "יוסף", "לא", "שמיע", "לי", "הא", "שמעתתא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev sidePost2312 (evenInside : Bool) := !evenInside

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 29).take 2 = ["א\"ר", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 20).take 8 = ["נראה", "מבחוץ", "ושוה", "מבפנים", "אינו", "נידון", "משום", "לחי"]) ∧
    (sidePost2312 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 2 = ["ממה", "נפשך"]) ∧
    (sidePost2312 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForgottenSidePost
