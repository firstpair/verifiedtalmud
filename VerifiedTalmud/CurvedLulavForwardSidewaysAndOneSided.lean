import VerifiedTalmud.Catalog
/-! 32a:2–4. The flags mark a curve forward, which Rava disqualifies, and a curve to the side, which Rav Naḥman treats like forward. Either one disqualifies; the other version treats the side like backward. Plain Rav Naḥman is taken to be Rav Naḥman bar Ya’akov. The flags mark that the leaves grew on one side and that the other side of the spine is bare. Such a lulav is blemished and unfit. -/
namespace Talmud.CurvedLulavForwardSidewaysAndOneSided
open Catalog

def paragraph2 : List String := ["עקום", "דומה", "למגל", "אמר", "רבא", "לא", "אמרן", "אלא", "לפניו", "אבל", "לאחריו", "ברייתיה", "הוא"]
def paragraph3 : List String := ["אמר", "רב", "נחמן", "לצדדין", "כלפניו", "דמי", "ואמרי", "לה", "כלאחריו", "דמי"]
def paragraph4 : List String := ["ואמר", "רבא", "האי", "לולבא", "דסליק", "בחד", "הוצא", "בעל", "מום", "הוא", "ופסול:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev curvedUnfit (forward sideways : Bool) : Bool := forward || sideways
abbrev blemishedLulav (leavesOneSide spineBareOther : Bool) : Bool := leavesOneSide && spineBareOther

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 2 = ["אמר", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 3 = ["לצדדין", "כלפניו", "דמי"]) ∧
    (curvedUnfit f s = true ↔ f = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (l b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 25).take 8 = ["האי", "לולבא", "דסליק", "בחד", "הוצא", "בעל", "מום", "הוא"]) ∧
    (blemishedLulav l b = true ↔ l = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

end Talmud.CurvedLulavForwardSidewaysAndOneSided
