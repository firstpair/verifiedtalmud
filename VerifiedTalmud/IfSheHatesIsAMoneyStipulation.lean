import VerifiedTalmud.Catalog
/-! 8:8:6. The clause “if she hates, if she is hated” is written in the contract; the second flag marks that it was written. It is a monetary stipulation, and monetary stipulations stand; the first flag marks a monetary stipulation. Rebbi Yose, who says this, is not named here because his name is followed by a full stop in the text. -/
namespace Talmud.IfSheHatesIsAMoneyStipulation
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי.", "וְאִילֵּין", "דְּכָתְבִין.", "אִין", "סְנָת", "אִין", "סְנוּת.", "תְּנַאי", "מָמוֹן", "הוּא", "וְקִיַימְנוּהָ", "רַבָּנִן."]

abbrev upheld (monetary writtenInKetubba : Bool) : Bool := monetary && writtenInKetubba

theorem textualCase (w : Bool) :
    ((words.drop 5).take 3 = ["אִין", "סְנָת", "אִין"]) ∧
    (upheld true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    ((words.drop 9).take 3 = ["תְּנַאי", "מָמוֹן", "הוּא"]) ∧
    (upheld m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.IfSheHatesIsAMoneyStipulation
