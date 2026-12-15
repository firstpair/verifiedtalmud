import VerifiedTalmud.Catalog
/-! 18b:16. Eliezer’s statement ends before the exposition attributed to Shimon ben Pazi. The speech marker separates the two attributions. The ordered list follows the three different actions negated in the Psalm exposition. -/
namespace Talmud.WalkingStandingAndSitting
open Catalog

def words : List String := ["אמר", "רבי", "אליעזר", "קשה", "היא", "שתחילת'", "יסורין", "וסופו", "כלייה", "דרש", "ר'", "שמעון", "בן", "פזי", "אשרי", "האיש", "אשר", "לא", "הלך", "לטרטיאות", "ולקרקסיאות", "של", "עובדי", "כוכבים", "ובדרך", "חטאים", "לא", "עמד", "זה", "שלא", "עמד", "בקנגיון", "ובמושב", "לצים", "לא", "ישב", "שלא", "ישב", "בתחבולות"]

inductive Posture where | walk | stand | sit deriving DecidableEq
abbrev exposition := [Posture.walk,.stand,.sit]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 10).take 4 = ["ר'", "שמעון", "בן", "פזי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 3).take 6 = ["קשה", "היא", "שתחילת'", "יסורין", "וסופו", "כלייה"] ∧
     (words.drop 9).take 5 = ["דרש", "ר'", "שמעון", "בן", "פזי"]) ∧
    (words.take 3 = ["אמר","רבי","אליעזר"] ∧ (words.drop 9).take 5 = ["דרש","ר'","שמעון","בן","פזי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 16).take 3 = ["אשר", "לא", "הלך"] ∧
     (words.drop 24).take 4 = ["ובדרך", "חטאים", "לא", "עמד"] ∧
     (words.drop 32).take 4 = ["ובמושב", "לצים", "לא", "ישב"]) ∧
    (exposition.Nodup ∧ exposition.take 2 = [.walk,.stand] ∧ exposition.getLast? = some .sit) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WalkingStandingAndSitting
