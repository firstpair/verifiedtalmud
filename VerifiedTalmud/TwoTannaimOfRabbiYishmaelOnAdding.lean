import VerifiedTalmud.Catalog
/-! 23a:5. The first flag marks that the baraita lets readers be added, the second that the mishna (the school of Rabbi Yishmael) does. One version forbids adding readers and the other permits it, so they contradict. The first flag marks that both versions come from one tanna, the second that they differ. Two tanna’im transmitted Rabbi Yishmael’s view differently, so differing versions are no contradiction. -/
namespace Talmud.TwoTannaimOfRabbiYishmaelOnAdding
open Catalog

def words : List String := ["קשיא", "דר'", "ישמעאל", "אדר'", "ישמעאל", "תרי", "תנאי", "אליבא", "דרבי", "ישמעאל"]

abbrev contradicts (baraitaAdds mishnaAdds : Bool) : Bool := baraitaAdds != mishnaAdds
abbrev reconciled (sameTanna differ : Bool) : Bool := !sameTanna || !differ

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 8).take 2 = ["דרבי", "ישמעאל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["קשיא", "דר'", "ישמעאל", "אדר'", "ישמעאל"]) ∧
    (contradicts false true = true ∧ contradicts a a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 5 = ["תרי", "תנאי", "אליבא", "דרבי", "ישמעאל"]) ∧
    (reconciled false d = true ∧ reconciled true true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoTannaimOfRabbiYishmaelOnAdding
