import VerifiedTalmud.Catalog
/-! 70a:19–21. The first flag says the givers joined the eiruv, the second that the receivers did. The baraita allows renunciation only from those who did not join to those who did; two who joined may not give to two who did not, and two who did not may not give to two who did not. Rava put the dilemma about an heir to Rav Naḥman; plain רב נחמן is taken as Rav Naḥman bar Ya’akov, the usual partner of Rava. The function maps the questioner to the one asked. -/
namespace Talmud.HeirRenouncingCourtyardRights
open Catalog

def paragraph19 : List String := ["ואין", "שנים", "שעירבו", "נותנין", "רשותן", "לשנים", "שלא", "עירבו", "הא", "תו", "למה", "לי", "לא", "צריכא", "דבטיל", "ליה", "חד", "מינייהו", "לחבריה", "מהו", "דתימא", "לשתרי", "ליה", "קמ\"ל", "כיון", "דבעידנא", "דבטיל", "לא", "הוו", "ליה", "שריותא", "בהא", "חצר", "לא"]
def paragraph20 : List String := ["ואין", "שנים", "שלא", "עירבו", "נותנין", "רשותן", "לשנים", "שלא", "עירבו", "הא", "תו", "למה", "לי", "לא", "צריכא", "דאמרי", "קני", "על", "מנת", "להקנות"]
def paragraph21 : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "יורש", "מהו", "שיבטל", "רשות"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev mayRenounce (giverJoined receiverJoined : Bool) : Bool := !giverJoined && receiverJoined
abbrev askedOf (p : Person) : Option Person := if p = «rava» then some «rav-nachman-b-yaakov» else none

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 56).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 57).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase (g r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 34).take 9 = ["ואין", "שנים", "שלא", "עירבו", "נותנין", "רשותן", "לשנים", "שלא", "עירבו"]) ∧
    (mayRenounce g r = true ↔ g = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 54).take 9 = ["בעא", "מיניה", "רבא", "מרב", "נחמן", "יורש", "מהו", "שיבטל", "רשות"]) ∧
    (askedOf «rava» = some «rav-nachman-b-yaakov» ∧ askedOf «rav-nachman-b-yaakov» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeirRenouncingCourtyardRights
