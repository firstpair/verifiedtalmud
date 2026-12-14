import VerifiedTalmud.Catalog
/-! 102a:15–16. The first flag marks that she removed the shoe, the second that most of the heel is out. If he removed most of his foot, her ḥalitza is invalid; it is valid only when she removes it. -/
namespace Talmud.ReleaseByMostOfTheHeel
open Catalog

def paragraph15 : List String := ["סימן", "התרת", "יבמה", "סנדל:", "אמר", "רב", "יהודה", "אמר", "רב", "התרת", "יבמה", "לשוק", "בשמיטת", "רוב", "העקב"]
def paragraph16 : List String := ["מיתיבי", "הותרו", "רצועות", "מנעל", "וסנדל", "או", "ששמט", "רוב", "הרגל", "חליצתה", "פסולה"]

def words : List String := paragraph15 ++ paragraph16
abbrev valid (sheRemoved mostOff : Bool) : Bool := sheRemoved && mostOff

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 6).take 4 = ["יהודה", "אמר", "רב", "התרת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 6 = ["התרת", "יבמה", "לשוק", "בשמיטת", "רוב", "העקב"]) ∧
    (valid s true = s ∧ valid true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 6 = ["או", "ששמט", "רוב", "הרגל", "חליצתה", "פסולה"]) ∧
    (valid false h = false ∧ (valid s h = true ↔ s = true ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.ReleaseByMostOfTheHeel
