import VerifiedTalmud.Catalog
/-! 12b:28. “No longer” is not absolute; the flag says whether the name is Israel. Israel is primary and Jacob secondary. -/
namespace Talmud.JacobSecondaryToIsrael
open Catalog

def words : List String := ["כיוצא", "בו", "אתה", "אומר", "(בראשית", "לה,", "י)", "לא", "יקרא", "שמך", "עוד", "יעקב", "כי", "אם", "ישראל", "יהיה", "שמך"]

abbrev primary2455 (israel : Bool) : Bool := israel

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 10).take 2 = ["עוד", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «jacob» = true ∧
     (words.drop 7).take 5 = ["לא", "יקרא", "שמך", "עוד", "יעקב"]) ∧
    (primary2455 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jacob» = true ∧
     (words.drop 12).take 5 = ["כי", "אם", "ישראל", "יהיה", "שמך"]) ∧
    (primary2455 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JacobSecondaryToIsrael
