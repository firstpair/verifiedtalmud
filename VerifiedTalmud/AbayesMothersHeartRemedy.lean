import VerifiedTalmud.Catalog
/-! 29b:13. Abaye reports his mother’s remedy for weakness of the heart: roast the right thigh of a ram on the dung of grazing cattle from Nisan. The flags mark dung available and willow twigs available. If there is none, willow twigs are used. -/
namespace Talmud.AbayesMothersHeartRemedy
open Catalog

def words : List String := ["ואמר", "אביי", "אמרה", "לי", "אם", "האי", "מאן", "דאית", "ליה", "חולשא", "דליבא", "לייתי", "בישרא", "דאטמא", "ימינא", "דדיכרא", "ולייתי", "כבויי", "דרעיתא", "דניסן", "ואי", "ליכא", "כבויי", "דרעיתא", "לייתי", "סוגייני", "דערבתא", "וניכבביה", "וניכול", "ונשתי", "בתריה", "חמרא", "מרקא:"]

abbrev fuel (nisanDung willowTwigs : Bool) : String := if nisanDung then "dung" else if willowTwigs then "willow" else "none"

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["ואמר", "אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["ולייתי", "כבויי", "דרעיתא", "דניסן"]) ∧
    (fuel true w = "dung") := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 20).take 7 = ["ואי", "ליכא", "כבויי", "דרעיתא", "לייתי", "סוגייני", "דערבתא"]) ∧
    (fuel false true = "willow" ∧ fuel false false = "none") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayesMothersHeartRemedy
