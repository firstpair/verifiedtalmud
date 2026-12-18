import VerifiedTalmud.Catalog
/-! 30b:1–2. The flags say whether he would lose his own and whether it is beneath an elder’s dignity. An elder for whom it is undignified. -/
namespace Talmud.YourOwnTakesPrecedence
open Catalog

def paragraph1 : List String := ["לא", "יהיה", "בך", "אביון", "שלך", "קודם", "לשל", "כל", "אדם"]
def paragraph2 : List String := ["אלא", "לזקן", "ואינו", "לפי", "כבודו"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustReturn3239 (ownLoss elderlyDignity : Bool) : Bool := !ownLoss && !elderlyDignity

theorem textualCase  :
    ((words.drop 0).take 9 = ["לא", "יהיה", "בך", "אביון", "שלך", "קודם", "לשל", "כל", "אדם"]) ∧
    (mustReturn3239 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["אלא", "לזקן", "ואינו", "לפי", "כבודו"]) ∧
    (mustReturn3239 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YourOwnTakesPrecedence
