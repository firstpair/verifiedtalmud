import VerifiedTalmud.Catalog
/-! 6b:17–18. Record the seating as the paragraph gives it. Rav Yosef sits behind Rabbi Abba, who sits before Rav Huna. The chain of seating ends with Rav Huna. The dyeing case identifies which ruling of Rabbi Yehuda is meant. -/
namespace Talmud.SeatingBeforeRavHuna
open Catalog

def paragraph17 : List String := ["יתיב", "רב", "יוסף", "אחוריה", "דר'", "אבא", "ויתיב", "רבי", "אבא", "קמיה", "דרב", "הונא", "ויתיב", "וקאמר", "הלכתא", "כרבי", "יהושע", "בן", "קרחה", "והלכתא", "כר'", "יהודה"]
def paragraph18 : List String := ["הלכתא", "כרבי", "יהושע", "הא", "דאמרן", "כר'", "יהודה", "דתניא", "הנותן", "צמר", "לצבע", "לצבוע", "לו", "אדום", "וצבעו", "שחור", "שחור", "וצבעו", "אדום"]

def words : List String := paragraph17 ++ paragraph18
abbrev seatedBefore (p : Person) : Option Person := if p = «rav-yosef-b-chiyya» then some «rabbi-abba» else if p = «rabbi-abba» then some «rav-huna» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["יתיב", "רב", "יוסף"]) else
  if p = «rabbi-abba» then decide ((words.drop 3).take 3 = ["אחוריה", "דר'", "אבא"]) else
  if p = «rav-huna» then decide ((words.drop 9).take 3 = ["קמיה", "דרב", "הונא"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 16).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 12 = ["יתיב", "רב", "יוסף", "אחוריה", "דר'", "אבא", "ויתיב", "רבי", "אבא", "קמיה", "דרב", "הונא"]) ∧
    (seatedBefore «rav-yosef-b-chiyya» = some «rabbi-abba» ∧ seatedBefore «rabbi-abba» = some «rav-huna») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 8 = ["לצבוע", "לו", "אדום", "וצבעו", "שחור", "שחור", "וצבעו", "אדום"]) ∧
    (seatedBefore «rav-huna» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeatingBeforeRavHuna
