import VerifiedTalmud.Catalog
/-! 10b:10. Jacob’s meeting with Rachel supplies one counterexample. The objection concerns the unqualified word. The first creation day repeats the opening but describes evening and morning. -/
namespace Talmud.VayhiWithoutGrief
open Catalog

def words : List String := ["והכתיב", "(מלכים", "א", "ו,", "א)", "ויהי", "בשמונים", "שנה", "וארבע", "מאות", "שנה", "והכתיב", "(בראשית", "כט,", "י)", "ויהי", "כאשר", "ראה", "יעקב", "את", "רחל", "והכתיב", "ויהי", "ערב", "ויהי", "בקר", "יום", "אחד", "והאיכא", "שני", "והאיכא", "שלישי", "והאיכא", "טובא"]

abbrev meeting115 := (words.drop 15).take 6
abbrev creation115 := (words.drop 22).take 6

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 18).take 1 = ["יעקב"]) else
  if p = «rachel» then decide ((words.drop 20).take 1 = ["רחל"]) else
  false

theorem textualCase  :
    (inPassage «jacob» = true ∧
     inPassage «rachel» = true ∧
     (words.drop 15).take 6 = ["ויהי", "כאשר", "ראה", "יעקב", "את", "רחל"]) ∧
    (meeting115 = ["ויהי","כאשר","ראה","יעקב","את","רחל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jacob» = true ∧
     inPassage «rachel» = true ∧
     (words.drop 22).take 6 = ["ויהי", "ערב", "ויהי", "בקר", "יום", "אחד"]) ∧
    (creation115.head? = meeting115.head? ∧ creation115 ≠ meeting115) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VayhiWithoutGrief
