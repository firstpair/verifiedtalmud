import VerifiedTalmud.Catalog
/-! 25a:20–21. Rav Ḥaga, who tells this of himself, has no catalog entry and is not modeled. Assume one fast a day. True marks the right side and false the left. Rav Huna, who is brought into the cave, is given no side in this record. -/
namespace Talmud.HunaBurialPlacement
open Catalog

def paragraph20 : List String := ["מאן", "מעייל", "ליה", "אמר", "להו", "רב", "חגא", "אנא", "מעיילנא", "ליה", "דאוקמתיה", "לתלמודאי", "כי", "הוינא", "בר", "תמני", "סרי", "שנין", "ולא", "חזי", "לי", "קרי", "ומשמע", "ליה", "קמיה", "וידעי", "בעובדיה", "דיומא", "חד", "אתהפיכא", "ליה", "רצועה", "דתפילין", "ויתיב", "עלה", "ארבעין", "תעניתא"]
def paragraph21 : List String := ["עייליה", "הוה", "גני", "יהודה", "מימיניה", "דאבוה", "וחזקיה", "משמאליה", "אמר", "ליה", "יהודה", "לחזקיה", "קום", "מדוכתיך", "דלאו", "אורח", "ארעא", "דקאים", "רב", "הונא", "בהדי", "דקאים", "קם", "בהדיה", "עמודא", "דנורא", "חזייה", "רב", "חגא", "איבעית", "זקפיה", "לארוניה", "ונפק", "אתא", "והאי", "דלא", "איענש", "ענש", "משום", "דזקפיה", "לארוניה", "דרב", "הונא"]

def words : List String := paragraph20 ++ paragraph21
abbrev side (p : Person) : Option Bool := if p = «yehudah-b-hiyya» then some true else if p = «hizkiyah-b-hiyya» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 55).take 2 = ["רב", "הונא"]) else
  if p = «yehudah-b-hiyya» then decide ((words.drop 40).take 1 = ["יהודה"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 43).take 1 = ["וחזקיה"]) else
  false

theorem textualCase (f w : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 33).take 4 = ["ויתיב", "עלה", "ארבעין", "תעניתא"]) ∧
    (f = 40 → 7*w ≤ f → w ≤ 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 38).take 7 = ["הוה", "גני", "יהודה", "מימיניה", "דאבוה", "וחזקיה", "משמאליה"]) ∧
    (side «yehudah-b-hiyya» = some true ∧ side «hizkiyah-b-hiyya» = some false ∧ side «rav-huna» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunaBurialPlacement
