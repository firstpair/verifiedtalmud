import VerifiedTalmud.Catalog
/-! 37a:16–17. Here he comes to clear himself before Heaven, as “he admitted of his own accord” shows; Rabbi Tarfon appears only as an abbreviation. The flags mark a robber acting from conscience and a demand by the claimants. Rav Yehuda in Rav’s name: he is silent; Rav Mattana in Rav’s name gives another view. -/
namespace Talmud.ClaimantsAndTheSilentRobber
open Catalog

def paragraph16 : List String := ["התם", "דקא", "תבעי", "ליה", "הכא", "בבא", "לצאת", "ידי", "שמים", "דיקא", "נמי", "דקתני", "שהודה", "מפי", "עצמו", "שמע", "מינה"]
def paragraph17 : List String := ["אמר", "מר", "התם", "דקא", "תבעי", "ליה", "והלה", "מה", "טוען", "רב", "יהודה", "אמר", "רב", "הלה", "שותק", "רב", "מתנה", "אמר", "רב", "הלה"]

def words : List String := paragraph16 ++ paragraph17
abbrev paysBoth (outOfConscience claimed : Bool) := outOfConscience && !claimed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 27).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 26).take 1 = ["רב"]) else
  if p = «rav-matenah» then decide ((words.drop 33).take 1 = ["מתנה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 4).take 5 = ["הכא", "בבא", "לצאת", "ידי", "שמים"]) ∧
    (paysBoth true false = true ∧ paysBoth c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 30).take 2 = ["הלה", "שותק"]) ∧
    (paysBoth false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ClaimantsAndTheSilentRobber
