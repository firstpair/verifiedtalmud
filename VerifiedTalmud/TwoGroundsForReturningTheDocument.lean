import VerifiedTalmud.Catalog
/-! 18b:19–20. Assume a mark is supplied. Without independent recognition, a decisive mark works even if ordinary marks have only rabbinic force. The narrative continues on 19a. Rabba bar bar Ḥana also offered visual recognition, leaving the actual basis of return uncertain. -/
namespace Talmud.TwoGroundsForReturningTheDocument
open Catalog

def paragraph19 : List String := ["רב", "אשי", "מספקא", "ליה", "סימנים", "אי", "דאורייתא", "אי", "דרבנן"]
def paragraph20 : List String := ["רבה", "בר", "בר", "חנה"]

def words : List String := paragraph19 ++ paragraph20
abbrev return259 (decisive ordinaryTorah recognition : Bool) := decisive || ordinaryTorah || recognition

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 9).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 0).take 9 = ["רב", "אשי", "מספקא", "ליה", "סימנים", "אי", "דאורייתא", "אי", "דרבנן"]) ∧
    ((return259 d true false && return259 d false false) = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 9).take 4 = ["רבה", "בר", "בר", "חנה"]) ∧
    (return259 false t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoGroundsForReturningTheDocument
