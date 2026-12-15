import VerifiedTalmud.Catalog
/-! 42b:11. He must cast them into the Dead Sea, whether the vessels are honored or despised. The flags are a figure, an honored vessel, and Rabban Shimon ben Gamliel's view. Figures on honored vessels are forbidden; those on despised vessels are permitted. He is taken to be the Tanna Rabban Shimon ben Gamliel II. -/
namespace Talmud.FiguresOnHonoredAndDespisedVessels
open Catalog

def words : List String := ["מתני׳", "המוצא", "כלים", "ועליהם", "צורת", "חמה", "צורת", "לבנה", "צורת", "דרקון", "יוליכם", "לים", "המלח", "רבן", "שמעון", "בן", "גמליאל", "אומר", "שעל", "המכובדין", "אסורין", "שעל", "המבוזין", "מותרין:"]

abbrev forbidden (figure honored rsg : Bool) : Bool := figure && (honored || !rsg)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 13).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 3 = ["יוליכם", "לים", "המלח"]) ∧
    (forbidden true h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 5 = ["שעל", "המכובדין", "אסורין", "שעל", "המבוזין"]) ∧
    (forbidden true true true = true ∧ forbidden f false true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FiguresOnHonoredAndDespisedVessels
