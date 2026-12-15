import VerifiedTalmud.Catalog
/-! 48a:5. Compare a narrow and a general reading of Rabbi Yehuda’s customer exemption. Both include the money changer. Take the aligned storekeeper case as the second setting in which the dispute must be taught. -/
namespace Talmud.WhyRepeatTheOathDispute
open Catalog

def words : List String := ["ואי", "איתמר", "בהא", "בהא", "קאמר", "רבי", "יהודה", "אבל", "בהך", "אימא", "מודה", "להו", "לרבנן", "צריכא:"]

inductive Trade where | changer | shop deriving DecidableEq
abbrev exempt (extendsToShop : Bool) (t : Trade) := t = .changer ∨ extendsToShop = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 4 = ["בהא", "קאמר", "רבי", "יהודה"]) ∧
    (exempt e .changer) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Trade) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 7 = ["אבל", "בהך", "אימא", "מודה", "להו", "לרבנן", "צריכא:"]) ∧
    ((exempt true t ∧ ¬ exempt false t) ↔ t = .shop) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhyRepeatTheOathDispute
