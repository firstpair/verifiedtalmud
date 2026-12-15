import VerifiedTalmud.Catalog
/-! 13b:18. Rabbi (Yehuda HaNasi) taught his son Rabban Shimon; the text calls him “his son”, so the catalog’s rabbi-shimon-b-rabbi is used. The flags mark that the Sage whose teaching it was had been removed from the study hall and that the teaching was taught. From the surrounding story, his teaching is taught without his name, as “others say”. -/
namespace Talmud.RabbiTaughtHisSonAherim
open Catalog

def words : List String := ["מתני", "ליה", "רבי", "לרבן", "שמעון", "בריה", "אחרים", "אומרים", "אילו", "היה", "תמורה"]

abbrev quotedAnonymously (sageExpelled taught : Bool) : Bool := sageExpelled && taught
abbrev teacher : Person := «rabi»
abbrev pupil : Person := «rabbi-shimon-b-rabbi»

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 3).take 3 = ["לרבן", "שמעון", "בריה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 0).take 6 = ["מתני", "ליה", "רבי", "לרבן", "שמעון", "בריה"]) ∧
    (teacher = «rabi» ∧ pupil = «rabbi-shimon-b-rabbi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 6).take 5 = ["אחרים", "אומרים", "אילו", "היה", "תמורה"]) ∧
    (quotedAnonymously true t = t ∧ quotedAnonymously false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RabbiTaughtHisSonAherim
