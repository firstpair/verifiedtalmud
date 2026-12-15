import VerifiedTalmud.Catalog
/-! 7a:4–5. The first flag marks a party who loses money, the second one who gains something. The creditor who acquires a lien on the guarantor lost money, whereas the man here loses nothing; a party who loses binds the other whatever he gains. The flags are as before. The guarantor proves that one binds himself though he receives nothing, so neither losing nor gaining is required in every case; the Gemara compares the two in turn. -/
namespace Talmud.GuarantorAndCanaaniteSlaveForBetrothal
open Catalog

def paragraph4 : List String := ["מי", "דמי", "ערב", "האי", "דקא", "קני", "ליה", "קא", "חסר", "ממונא", "האי", "גברא", "קא", "קני", "לה", "להאי", "איתתא", "ולא", "קא", "חסר", "ולא", "מידי", "עבד", "כנעני", "יוכיח", "דלא", "קא", "חסר", "ממונא", "וקא", "קני", "נפשיה"]
def paragraph5 : List String := ["מי", "דמי", "התם", "הך", "דקא", "מקני", "קא", "קני", "הכא", "האי", "איתתא", "קא", "מקניא", "נפשה", "ולא", "קא", "קניא", "ולא", "מידי", "ערב", "יוכיח", "אע\"ג", "דלא", "קא", "מטי", "הנאה", "לידיה", "משעבד", "נפשיה"]

def words : List String := paragraph4 ++ paragraph5
abbrev binds (loses gains : Bool) : Bool := loses || gains

theorem textualCase (g : Bool) :
    ((words.drop 3).take 7 = ["האי", "דקא", "קני", "ליה", "קא", "חסר", "ממונא"]) ∧
    (binds true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (l : Bool) :
    ((words.drop 51).take 2 = ["ערב", "יוכיח"]) ∧
    (binds l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GuarantorAndCanaaniteSlaveForBetrothal
