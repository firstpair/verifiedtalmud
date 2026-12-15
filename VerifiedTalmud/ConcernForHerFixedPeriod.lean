import VerifiedTalmud.Catalog
/-! 16a:16–17. If she has a fixed period she must be concerned on its day. The first flag is a fixed period; the second that the blood came on its projected day. One Sage, Rabbi, holds that fixed periods apply by Torah law. The first flag is Rabbi’s view; the second that fixed periods are in question. -/
namespace Talmud.ConcernForHerFixedPeriod
open Catalog

def paragraph16 : List String := ["רבי", "אומר", "אם", "יש", "לה", "וסת", "חוששת", "לוסתה"]
def paragraph17 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "וסתות", "דאורייתא", "ומר", "סבר", "וסתות", "דרבנן"]

def words : List String := paragraph16 ++ paragraph17
abbrev concerned (hasFixedPeriod onItsDay : Bool) : Bool := hasFixedPeriod && onItsDay
abbrev torahLaw (rabbiView : Bool) (fixedPeriods : Bool) : Bool := rabbiView && fixedPeriods

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["רבי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 8 = ["רבי", "אומר", "אם", "יש", "לה", "וסת", "חוששת", "לוסתה"]) ∧
    (concerned true true = true ∧ concerned false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 4 = ["דמר", "סבר", "וסתות", "דאורייתא"]) ∧
    (torahLaw true true = true ∧ torahLaw false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ConcernForHerFixedPeriod
