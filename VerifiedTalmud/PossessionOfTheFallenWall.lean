import VerifiedTalmud.Catalog
/-! 4a:11. Use equal shares in an even total and assume the original joint construction. The fall does not displace the presumption. Take a positive common stock. Compare the mover’s presumed share with the entire amount in his possession. -/
namespace Talmud.PossessionOfTheFallenWall
open Catalog

def words : List String := ["לפיכך", "אם", "נפל", "הכותל", "המקום", "והאבנים", "של", "שניהם:", "פשיטא", "לא", "צריכא", "דנפל", "לרשותא", "דחד", "מינייהו", "אי", "נמי", "דפנינהו", "חד", "לרשותא", "דידיה", "מהו", "דתימא", "ניהוי", "אידך", "המוציא", "מחבירו", "עליו", "הראיה", "קמ\"ל:"]

abbrev possession (fellOnOne movedByOne : Bool) (half : Nat) := if fellOnOne || movedByOne then half + half else half
abbrev titleShares (total : Nat) := (total / 2, total - total / 2)

theorem textualCase (h : Nat) :
    ((words.drop 0).take 8 = ["לפיכך", "אם", "נפל", "הכותל", "המקום", "והאבנים", "של", "שניהם:"] ∧
     (words.drop 11).take 4 = ["דנפל", "לרשותא", "דחד", "מינייהו"]) ∧
    ((titleShares (h+h)).2 * 2 = possession true false h) := by
  refine ⟨by decide, ?_⟩
  unfold titleShares possession; simp <;> omega

theorem consequence (h : Nat) :
    ((words.drop 15).take 6 = ["אי", "נמי", "דפנינהו", "חד", "לרשותא", "דידיה"] ∧
     (words.drop 25).take 5 = ["המוציא", "מחבירו", "עליו", "הראיה", "קמ\"ל:"]) ∧
    (0 < h → (titleShares (h+h)).1 < possession false true h) := by
  refine ⟨by decide, ?_⟩
  simp [possession] <;> omega

end Talmud.PossessionOfTheFallenWall
