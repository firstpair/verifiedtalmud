import VerifiedTalmud.Catalog
/-! 10a:7. The two readings of stretching concern laying the warp alone and tightening a loose cord. With the accepted meaning of full interlacing held fixed, they differ when precisely one description applies. Laying the warp alone without tightening an existing loose cord fits only the first reading. Tightening without laying a warp fits only the other. -/
namespace Talmud.RavinOnBedRopes
open Catalog

def words : List String := ["אלא", "כי", "אתא", "רבין", "אמר", "במסרגין", "כולי", "עלמא", "לא", "פליגי", "דשתי", "וערב", "אלא", "כי", "פליגי", "בממתחין", "מר", "סבר", "ממתחין", "שתי", "בלא", "ערב", "ומר", "סבר", "שאם", "היה", "רפוי", "ממתחו"]

def described (warpOnlyReading warpOnly loosePulled : Bool) := if warpOnlyReading then warpOnly else loosePulled

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 3).take 1 = ["רבין"]) else
  false

theorem textualCase (w l : Bool) :
    (inPassage «ravin» = true ∧
     (words.drop 5).take 7 = ["במסרגין", "כולי", "עלמא", "לא", "פליגי", "דשתי", "וערב"] ∧
     (words.drop 16).take 12 = ["מר", "סבר", "ממתחין", "שתי", "בלא", "ערב", "ומר", "סבר", "שאם", "היה", "רפוי", "ממתחו"]) ∧
    (described true w l ≠ described false w l ↔ w ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

theorem consequence (b : Bool) :
    (inPassage «ravin» = true ∧
     (words.drop 16).take 6 = ["מר", "סבר", "ממתחין", "שתי", "בלא", "ערב"] ∧
     (words.drop 22).take 6 = ["ומר", "סבר", "שאם", "היה", "רפוי", "ממתחו"]) ∧
    (described b true false = b ∧ described b false true = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavinOnBedRopes
