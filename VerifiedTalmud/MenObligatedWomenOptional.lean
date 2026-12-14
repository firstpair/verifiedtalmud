import VerifiedTalmud.Catalog
/-! 91b:13–14. The flags mark the first night, a man, and Rabbi Shimon’s view. For the first tanna, only the first night is obligatory, for men and women alike. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. The flags are as before. There is no Paschal lamb on the other days, so the optional clause concerns matza and bitter herbs; after the first night nothing is obligatory on either view. -/
namespace Talmud.MenObligatedWomenOptional
open Catalog

def paragraph13 : List String := ["ת\"ר", "פסח", "ומצה", "ומרור", "בראשון", "חובה", "מכאן", "ואילך", "רשות", "ר'", "שמעון", "אומר", "באנשים", "חובה", "ובנשים", "רשות"]
def paragraph14 : List String := ["אהייא", "קאי", "אילימא", "אפסח", "פסח", "כל", "שבעה", "מי", "איכא", "ואלא", "אמצה", "ומרור", "אימא", "סיפא", "ר\"ש", "אומר", "באנשים", "חובה", "ובנשים", "רשות"]

def words : List String := paragraph13 ++ paragraph14
abbrev obligatory (firstNight isMan shimonView : Bool) : Bool := firstNight && (isMan || !shimonView)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 3 = ["שמעון", "אומר", "באנשים"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 8 = ["פסח", "ומצה", "ומרור", "בראשון", "חובה", "מכאן", "ואילך", "רשות"]) ∧
    (obligatory f m false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (m s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 5 = ["פסח", "כל", "שבעה", "מי", "איכא"]) ∧
    (obligatory false m s = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.MenObligatedWomenOptional
