import VerifiedTalmud.Catalog
/-! 9b:1. The first flag marks Rabbi Yehuda’s view, the second an upper sukka fit for dwelling. For the first tanna the lower sukka is unfit in any case. Rabbi Yehuda holds the lower one fit when the upper is not fit for dwelling, and unfit when it is. -/
namespace Talmud.SukkaAtopASukka
open Catalog

def words : List String := ["מתני׳", "העושה", "סוכתו", "תחת", "האילן", "כאילו", "עשאה", "בתוך", "הבית", "סוכה", "על", "גבי", "סוכה", "העליונה", "כשרה", "והתחתונה", "פסולה", "ר'", "יהודה", "אומר", "אם", "אין", "דיורין", "בעליונה", "התחתונה", "כשרה:"]

abbrev lowerFit (yehudaView upperInhabited : Bool) : Bool := yehudaView && !upperInhabited

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 4 = ["העליונה", "כשרה", "והתחתונה", "פסולה"]) ∧
    (lowerFit false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 5 = ["אם", "אין", "דיורין", "בעליונה", "התחתונה"]) ∧
    (lowerFit true false = true ∧ lowerFit true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkaAtopASukka
