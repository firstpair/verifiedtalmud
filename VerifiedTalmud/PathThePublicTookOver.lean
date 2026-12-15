import VerifiedTalmud.Catalog
/-! 28a:25–26. He would say: take yours and give me mine; flags: the public established it, he is its owner. Rav Yehuda: a path the public has established may not be ruined, so even the owner may not take it back. -/
namespace Talmud.PathThePublicTookOver
open Catalog

def paragraph25 : List String := ["אי", "הכי", "אמאי", "שלו", "לא", "הגיעו", "לימא", "להו", "שקולו", "דידכו", "והבו", "לי", "דידי"]
def paragraph26 : List String := ["משום", "דרב", "יהודה", "דאמר", "רב", "יהודה", "מיצר", "שהחזיקו", "בו", "רבים", "אסור", "לקלקלו"]

def words : List String := paragraph25 ++ paragraph26
abbrev mayReclaim (publicUsed owner : Bool) : Bool := owner && !publicUsed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 7 = ["לימא", "להו", "שקולו", "דידכו", "והבו", "לי", "דידי"]) ∧
    (mayReclaim false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 19).take 6 = ["מיצר", "שהחזיקו", "בו", "רבים", "אסור", "לקלקלו"]) ∧
    (mayReclaim true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PathThePublicTookOver
