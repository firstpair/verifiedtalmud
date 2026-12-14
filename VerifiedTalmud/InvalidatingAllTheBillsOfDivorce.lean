import VerifiedTalmud.Catalog
/-! 20a:7–8. The flags mark that the husband wrote it himself and that the Sages transferred the writing to him. Rava answers Rav Ḥisda that the transfer suffices. The flags mark that the material has value and that the bill is handed over. A bill written on material forbidden for benefit is valid, so handing it over is the giving. -/
namespace Talmud.InvalidatingAllTheBillsOfDivorce
open Catalog

def paragraph7 : List String := ["אמר", "רב", "חסדא", "יכילנא", "למיפסלינהו", "לכולי", "גיטי", "דעלמא", "אמר", "לי'", "רבא", "מאי", "טעמא", "אילימא", "משום", "דכתיב", "(דברים", "כד,", "ג)", "וכתב", "והכא", "איהי", "קא", "כתבה", "ליה", "ודילמא", "אקנויי", "אקנו", "ליה", "רבנן"]
def paragraph8 : List String := ["ואלא", "משום", "דכתיב", "ונתן", "והכא", "לא", "יהיב", "לה", "מידי", "דלמא", "נתינת", "גט", "היא", "תדע", "דשלחו", "מתם", "כתבו", "על", "איסורי", "הנאה", "כשר:"]

def words : List String := paragraph7 ++ paragraph8
abbrev writtenByHim (husbandWrote rabbisTransferred : Bool) : Bool := husbandWrote || rabbisTransferred
abbrev givingSuffices (hasValue handedOver : Bool) : Bool := handedOver

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 4 = ["אמר", "רב", "חסדא", "יכילנא"]) else
  if p = «rava» then decide ((words.drop 8).take 3 = ["אמר", "לי'", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 5 = ["ודילמא", "אקנויי", "אקנו", "ליה", "רבנן"]) ∧
    (writtenByHim false true = true ∧ writtenByHim false false = false ∧ writtenByHim true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 45).take 5 = ["מתם", "כתבו", "על", "איסורי", "הנאה"]) ∧
    (givingSuffices false true = true ∧ givingSuffices v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.InvalidatingAllTheBillsOfDivorce
