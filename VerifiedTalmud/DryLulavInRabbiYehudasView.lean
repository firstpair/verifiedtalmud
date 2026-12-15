import VerifiedTalmud.Catalog
/-! 31b:2. Rabbi Yehuda, the Tanna Rabbi Yehuda bar Ilai, says even dry ones are fit; the flags mark dryness and his view. The Gemara answers that he spoke only of the lulav, so nothing follows about the etrog; the flags mark a lulav and an etrog. -/
namespace Talmud.DryLulavInRabbiYehudasView
open Catalog

def words : List String := ["קתני", "מיהת", "רבי", "יהודה", "אומר", "אף", "יבשין", "כשרין", "מאי", "לאו", "אאתרוג", "לא", "אלולב"]

abbrev fit (dry yehudaView : Bool) : Bool := !dry || yehudaView
abbrev covers (isLulav isEtrog : Bool) : Bool := isLulav && !isEtrog

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 3 = ["אף", "יבשין", "כשרין"]) ∧
    (fit true true = true ∧ fit true false = false ∧ fit false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 2 = ["לא", "אלולב"]) ∧
    (covers true false = true ∧ covers l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DryLulavInRabbiYehudasView
