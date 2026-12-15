import VerifiedTalmud.Catalog
/-! 140b:13–14. The flags mark a new mat and sitting on it. Its dampness ruins his garments. The speaker is Rav Ḥisda (וא"ר חסדא). The flags mark sending the clothes to the host and a stain the host might see. He would be demeaned; it is not proper conduct. -/
namespace Talmud.TheStudentsGarmentsAndTheHost
open Catalog

def paragraph13 : List String := ["וא\"ר", "חסדא", "בר", "בי", "רב", "לא", "ליתיב", "אציפתא", "חדתא", "דמכליא", "מאניה"]
def paragraph14 : List String := ["וא\"ר", "חסדא", "בר", "בי", "רב", "לא", "לישדר", "מאניה", "לאושפיזיה", "לחווריה", "ליה", "דלאו", "אורח", "ארעא", "דילמא", "חזי", "ביה", "מידי", "ואתי", "למגניא"]

def words : List String := paragraph13 ++ paragraph14
abbrev ruinsClothes (newMat sitsOnIt : Bool) : Bool := newMat && sitsOnIt
abbrev mayEmbarrass (sendsToHost stained : Bool) : Bool := sendsToHost && stained

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 6 = ["לא", "ליתיב", "אציפתא", "חדתא", "דמכליא", "מאניה"]) ∧
    (ruinsClothes true s = s ∧ ruinsClothes false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 16).take 6 = ["לא", "לישדר", "מאניה", "לאושפיזיה", "לחווריה", "ליה"]) ∧
    (mayEmbarrass true t = t ∧ mayEmbarrass false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheStudentsGarmentsAndTheHost
