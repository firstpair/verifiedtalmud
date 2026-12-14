import VerifiedTalmud.Catalog
/-! 53b:13. The flags mark the statement and that we follow Rabbi Yehuda. The Gemara assigns it to him. The speaker, Rav Kahana, is left unnamed under the project rule. The flags mark that it is a signal and that the Torah made it a mitzva. With both, it is a mitzva despite being a signal. -/
namespace Talmud.BlastAndBlastAlike
open Catalog

def words : List String := ["ורבנן", "סימנא", "הוא", "ורחמנא", "שויה", "מצוה", "כמאן", "אזלא", "הא", "דאמר", "רב", "כהנא", "אין", "בין", "תקיעה", "לתרועה", "ולא", "כלום", "כמאן", "כרבי", "יהודה", "אי", "רבי", "יהודה", "פשיטא"]

abbrev noDifference (kahanaRule yehudaView : Bool) : Bool := kahanaRule && yehudaView
abbrev signalMadeMitzva (signal madeMitzva : Bool) : Bool := signal && madeMitzva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["כרבי", "יהודה", "אי"]) else
  false

theorem textualCase (k y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 6 = ["אין", "בין", "תקיעה", "לתרועה", "ולא", "כלום"]) ∧
    (noDifference k y = true ↔ k = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases y <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 5 = ["סימנא", "הוא", "ורחמנא", "שויה", "מצוה"]) ∧
    (signalMadeMitzva s m = true ↔ s = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.BlastAndBlastAlike
