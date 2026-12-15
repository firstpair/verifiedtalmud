import VerifiedTalmud.Catalog
/-! 11b:3–4. The first flag marks Beit Hillel’s view, the second that the shutters are those of shops; Beit Shammai forbid, and Beit Hillel permit even replacing them. Ulla says they are shutters of shop stalls, not of houses; with Beit Hillel’s view given (first flag true), the permission depends on the second flag. -/
namespace Talmud.ShopShuttersOnAFestival
open Catalog

def paragraph3 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "אין", "מסלקין", "את", "התריסין", "ביום", "טוב", "ובית", "הלל", "מתירין", "אף", "להחזיר:"]
def paragraph4 : List String := ["גמ׳", "מאי", "תריסין", "אמר", "עולא", "תריסי", "חנויות"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayRemoveShutters (followsHillel shopShutters : Bool) := followsHillel && shopShutters

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 18).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 10).take 4 = ["ובית", "הלל", "מתירין", "אף"]) ∧
    (mayRemoveShutters h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 20).take 2 = ["תריסי", "חנויות"]) ∧
    (mayRemoveShutters true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShopShuttersOnAFestival
