import VerifiedTalmud.Catalog
/-! 25a:15–16. The flags say the snake is like a beam and that its back is notched. A snake in Shapur’s days swallowed thirteen stables of straw, yet Shmuel answers that a notched back is meant, and no snake has that; a vow on it is an exaggeration. For sales: one who sells an olive-press beam must give one with a notched back. -/
namespace Talmud.SnakeWithANotchedBackLikeABeam
open Catalog

def paragraph15 : List String := ["אם", "לא", "ראיתי", "נחש", "כקורת", "בית", "הבד:", "ולא", "והא", "ההוא", "חויא", "דהוה", "בשני", "שבור", "מלכא", "רמו", "ליה", "תליסר", "אורוותא", "דתיבנא", "ובלע", "יתהון", "אמר", "שמואל", "בטרוף", "כולהו", "נחשי", "מיטרף", "טרפי", "אגבו", "טרוף", "קאמרינן"]
def paragraph16 : List String := ["ולתני", "טרוף", "מילתא", "אגב", "אורחיה", "קא", "משמע", "לן", "דקורת", "בית", "הבד", "גבו", "טרוף", "למאי", "נפקא", "מינה", "למקח", "וממכר", "לומר", "לך", "המוכר", "קורת", "בית", "הבד", "לחבירו", "אי", "גבו", "טרוף", "אין", "ואי", "לא", "לא:"]

def words : List String := paragraph15 ++ paragraph16
abbrev exaggeration (beamLike notchedBack : Bool) : Bool := beamLike && notchedBack
abbrev beamSaleValid (soldAsBeam notched : Bool) : Bool := !soldAsBeam || notched
abbrev stablesSwallowed : Nat := 13

def inPassage (p : Person) : Bool :=
  if p = «king-shapur» then decide ((words.drop 13).take 2 = ["שבור", "מלכא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «king-shapur» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 5 = ["רמו", "ליה", "תליסר", "אורוותא", "דתיבנא"]) ∧
    (stablesSwallowed = 13 ∧ exaggeration true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «king-shapur» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 57).take 6 = ["אי", "גבו", "טרוף", "אין", "ואי", "לא"]) ∧
    (beamSaleValid true n = n ∧ beamSaleValid false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SnakeWithANotchedBackLikeABeam
