import VerifiedTalmud.Catalog
/-! 68a:6–7. The flags mark that the ruling follows Beit Hillel and that the portion is designated retroactively. One may not merge with stored food. Same flags. One follows Beit Shammai, the other Beit Hillel, who allow retroactive designation, as with the entrance for a corpse. The schools are not entered as people. -/
namespace Talmud.RavOshayaOnMergingWithStore
open Catalog

def paragraph6 : List String := ["ונקני", "להו", "מר", "רביעתא", "דחלא", "בחביתא", "תניא", "אין", "משתתפין", "באוצר"]
def paragraph7 : List String := ["והא", "תניא", "משתתפין", "אמר", "רב", "אושעיא", "ל\"ק", "הא", "ב\"ש", "הא", "ב\"ה"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayUseStore (followsHillel designatedLater : Bool) : Bool := followsHillel && designatedLater

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 15).take 1 = ["אושעיא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 6).take 4 = ["תניא", "אין", "משתתפין", "באוצר"]) ∧
    (mayUseStore false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 10).take 6 = ["והא", "תניא", "משתתפין", "אמר", "רב", "אושעיא"]) ∧
    (mayUseStore true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavOshayaOnMergingWithStore
