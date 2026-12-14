import VerifiedTalmud.Catalog
/-! 8b:6–7. The flags mark cutting the simanim, cutting the jugular veins, and Rabbi Yehuda’s view. Rabbi Yehuda requires the jugular veins as well; the advice is to be careful to follow him. The first flag marks the whole tablets, the second the broken ones. Both the tablets and the broken tablets lay in the Ark, so an elder who forgot his learning keeps his honour. -/
namespace Talmud.VeinsAndBrokenTablets
open Catalog

def paragraph6 : List String := ["והזהרו", "בורידין", "כרבי", "יהודה", "דתנן", "רבי", "יהודה", "אומר", "עד", "שישחוט", "את", "הורידין"]
def paragraph7 : List String := ["והזהרו", "בזקן", "ששכח", "תלמודו", "מחמת", "אונסו", "דאמרינן", "לוחות", "ושברי", "לוחות", "מונחות", "בארון"]

def words : List String := paragraph6 ++ paragraph7
abbrev validSlaughter (pipes veins yehudaView : Bool) := pipes && (!yehudaView || veins)
abbrev inArk (whole broken : Bool) := whole || broken

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (v y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 4 = ["עד", "שישחוט", "את", "הורידין"]) ∧
    (validSlaughter true false true = false ∧ validSlaughter true true y = true ∧ validSlaughter true v false = true ∧ validSlaughter false v y = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases y <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 5 = ["לוחות", "ושברי", "לוחות", "מונחות", "בארון"]) ∧
    (inArk false true = true ∧ inArk true b = true ∧ inArk false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.VeinsAndBrokenTablets
