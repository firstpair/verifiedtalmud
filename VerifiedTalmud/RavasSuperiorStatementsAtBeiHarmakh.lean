import VerifiedTalmud.Catalog
/-! 2b:3–4. Rava raised a contradiction between two superior mishnayot (offerings and bills of divorce) and resolved it; Rav Pappa was absent. Two statements, one contradiction. Only offerings slaughtered not for their sake fail the owner; unspecified slaughter counts as for its sake. -/
namespace Talmud.RavasSuperiorStatementsAtBeiHarmakh
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "רבינא", "לרב", "פפא", "לא", "הוית", "גבן", "באורתא", "בתחומא", "בי", "חרמך", "דרמי", "רבא", "מילי", "מעלייתא", "אהדדי", "ושני", "להו"]
def paragraph4 : List String := ["מאי", "מילי", "מעלייתא", "תנן", "כל", "הזבחים", "שנזבחו", "שלא", "לשמן", "כו'", "טעמא", "דשלא", "לשמן", "הא", "סתמא", "עלו", "נמי", "לבעלים", "לשם", "חובה", "אלמא", "סתמא", "נמי", "כלשמן", "דמי"]

def words : List String := paragraph3 ++ paragraph4
abbrev ownerCredited (notForItsSake : Bool) := !notForItsSake

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["לרב", "פפא"]) else
  if p = «rava» then decide ((words.drop 12).take 2 = ["דרמי", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 7 = ["דרמי", "רבא", "מילי", "מעלייתא", "אהדדי", "ושני", "להו"]) ∧
    (["offerings", "bills of divorce"].length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 5 = ["אלמא", "סתמא", "נמי", "כלשמן", "דמי"]) ∧
    (ownerCredited false = true ∧ ownerCredited true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasSuperiorStatementsAtBeiHarmakh
