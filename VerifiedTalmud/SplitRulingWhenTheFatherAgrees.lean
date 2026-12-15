import VerifiedTalmud.Catalog
/-! 17a:1–2. The Gemara asks whether one ruling may follow two opposing views. The first flag is that Rabbi Yosei son of Rabbi Yehuda stands alone; the second that his father holds as he does. Yes, because his father, Rabbi Yehuda, holds his view on this matter; a lone view would not be followed against the Rabbis. -/
namespace Talmud.SplitRulingWhenTheFatherAgrees
open Catalog

def paragraph1 : List String := ["רישא", "רבי", "יוסי", "ברבי", "יהודה", "וסיפא", "רבנן"]
def paragraph2 : List String := ["אין", "משום", "דקאי", "אבוה", "בשיטתיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev splitRuling (yoseAlone fatherAgrees : Bool) : Bool := !yoseAlone || fatherAgrees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 1).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 7 = ["רישא", "רבי", "יוסי", "ברבי", "יהודה", "וסיפא", "רבנן"]) ∧
    (splitRuling false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 8).take 4 = ["משום", "דקאי", "אבוה", "בשיטתיה"]) ∧
    (splitRuling y true = true ∧ splitRuling true false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SplitRulingWhenTheFatherAgrees
