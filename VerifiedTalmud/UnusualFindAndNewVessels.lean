import VerifiedTalmud.Catalog
/-! 21a:9–10. Rabbi Yehuda: anything with an unusual feature, such as a cake of figs with a shard inside, must be announced. The first flag marks an unusual feature, the second a new vessel. Rabbi Shimon ben Elazar: any new vessel whose owner has not yet looked at it need not be announced. The flag marks an unusual feature, which does not matter to him. -/
namespace Talmud.UnusualFindAndNewVessels
open Catalog

def paragraph9 : List String := ["ר'", "יהודה", "אומר", "כל", "שיש", "בו", "שינוי", "חייב", "להכריז", "כיצד", "מצא", "עגול", "ובתוכו", "חרס", "ככר", "ובתוכו", "מעות"]
def paragraph10 : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר", "כל", "כלי", "אנפוריא", "אין", "חייב", "להכריז:"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustAnnounce (p : Person) (unusual newVessel : Bool) : Bool := if p = «rabbi-yehudah-b-ilai» then unusual else if p = «rabbi-shimon-b-elazar» then !newVessel else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 17).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 3).take 6 = ["כל", "שיש", "בו", "שינוי", "חייב", "להכריז"]) ∧
    (mustAnnounce «rabbi-yehudah-b-ilai» true v = true ∧ mustAnnounce «rabbi-yehudah-b-ilai» false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 22).take 6 = ["כל", "כלי", "אנפוריא", "אין", "חייב", "להכריז:"]) ∧
    (mustAnnounce «rabbi-shimon-b-elazar» u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UnusualFindAndNewVessels
