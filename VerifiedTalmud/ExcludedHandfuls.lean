import VerifiedTalmud.Catalog
/-! 83b:1. Rav Pappa’s exclusion from the class of offerings suited to the altar. -/
namespace Talmud.ExcludedHandfuls
open Catalog

def words : List String := ["גמ׳", "ראוי", "לו", "אין", "שאין", "ראוי", "לו", "לא", "למעוטי", "מאי", "אמר", "רב", "פפא", "למעוטי", "קמצין", "שלא", "קידשו", "בכלי"]

def answer (p : Person) := if p = «rav-pappa» then words.drop 13 else []
theorem question : (answer «rav-pappa»).head? = words[8]? ∧
    (answer «rav-pappa»).take 2 = ["למעוטי","קמצין"] := by decide
theorem qualification : (answer «rav-pappa»).drop 2 = ["שלא","קידשו","בכלי"] ∧
    (words.drop 4).take 4 = ["שאין","ראוי","לו","לא"] := by decide

end Talmud.ExcludedHandfuls
