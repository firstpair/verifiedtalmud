import VerifiedTalmud.Catalog
/-! 70a:13–14. The first flag marks sitting by the fire on a Nisan morning rubbed with oil, the second going out to sit in the sun afterwards. Rav Yehuda says one who does both is afflicted with weakness. Harm is graded 0 none, 1 weak children, 2 children with ra’atan. If he let blood, the children are weak; if both did, they have ra’atan. Rav Pappa limits this to one who tasted nothing after the bloodletting. -/
namespace Talmud.WeaknessFromFireAndSun
open Catalog

def paragraph13 : List String := ["אמר", "רב", "יהודה", "האי", "מאן", "דיתיב", "בצפרני", "ניסן", "גבי", "נורא", "ושייף", "משחא", "ונפיק", "ויתיב", "בשמשא", "אחזתו", "ויתק"]
def paragraph14 : List String := ["תנו", "רבנן", "הקיז", "דם", "ושימש", "מטתו", "הוויין", "לו", "בנים", "ויתקין", "הקיזו", "שניהם", "ושימשו", "הוויין", "להן", "בנים", "בעלי", "ראתן", "אמר", "רב", "פפא", "לא", "אמרן", "אלא", "דלא", "טעים", "מידי", "אבל", "טעים", "מידי", "לית", "לן", "בה"]

def words : List String := paragraph13 ++ paragraph14
abbrev afflicted (fireAndOilInNisan thenSatInSun : Bool) : Bool := fireAndOilInNisan && thenSatInSun
abbrev childrenHarm (heLetBlood sheLetBlood : Bool) : Nat := if heLetBlood && sheLetBlood then 2 else if heLetBlood then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-pappa» then decide ((words.drop 35).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 12).take 5 = ["ונפיק", "ויתיב", "בשמשא", "אחזתו", "ויתק"]) ∧
    (afflicted true true = true ∧ afflicted f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 27).take 8 = ["הקיזו", "שניהם", "ושימשו", "הוויין", "להן", "בנים", "בעלי", "ראתן"]) ∧
    (childrenHarm true false = 1 ∧ childrenHarm true true = 2 ∧ childrenHarm false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeaknessFromFireAndSun
