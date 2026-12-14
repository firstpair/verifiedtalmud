import VerifiedTalmud.Catalog
/-! 36a:8. The flags mark a grown woman and a deaf-mute. The baraita lists the deaf-mute, the imbecile, the grown woman and one injured by wood. The flags mark a blind woman and Sumkhos’s view, which he gives in Rabbi Meir’s name: she has no claim, while the first baraita gives her one. -/
namespace Talmud.BlindBrideAndTheVirginityClaim
open Catalog

def words : List String := ["משום", "דאית", "ליה", "למירמא", "אחריתי", "עילויה", "החרשת", "והשוטה", "והבוגרת", "ומוכת", "עץ", "אין", "להן", "טענת", "בתולים", "הסומא", "ואיילונית", "יש", "להן", "טענת", "בתולים", "סומכוס", "אומר", "משום", "ר\"מ", "סומא", "אין", "לה", "טענת", "בתולים"]

abbrev claim (grown deaf : Bool) := !grown && !deaf
abbrev blindClaim (blind sumkhos : Bool) := !(blind && sumkhos)

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 21).take 2 = ["סומכוס", "אומר"]) else
  false

theorem textualCase (d g : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 6).take 9 = ["החרשת", "והשוטה", "והבוגרת", "ומוכת", "עץ", "אין", "להן", "טענת", "בתולים"]) ∧
    (claim true d = false ∧ claim g true = false ∧ claim false false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> decide

theorem consequence (s b : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 25).take 5 = ["סומא", "אין", "לה", "טענת", "בתולים"]) ∧
    (blindClaim true true = false ∧ blindClaim false s = true ∧ blindClaim b false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.BlindBrideAndTheVirginityClaim
