import VerifiedTalmud.Catalog
/-! 65b:1–2. The flag marks Rabban Shimon ben Gamliel’s view, the number the months between pressing seasons. The first tanna requires twelve months; he requires one season to the next. He is taken as rabban-shimon-b-gamliel-(ii), the Tanna of the baraita. Between an early and a late season the gap may be less than twelve months, which suffices for Rabban Shimon ben Gamliel. -/
namespace Talmud.PressBasketsLeftDormant
open Catalog

def paragraph1 : List String := ["העקלים", "של", "נצרים", "ושל", "בצבוץ", "מנגבן", "של", "שיפא", "ושל", "גמי", "מיישנן", "וכמה", "מיישנן", "י\"ב", "חדש", "רשב\"ג", "אומר", "מניחן", "מגת", "לגת", "ומבד", "לבד"]
def paragraph2 : List String := ["היינו", "ת\"ק", "איכא", "בינייהו", "חרפי", "ואפלי"]

def words : List String := paragraph1 ++ paragraph2
abbrev dormantMonths (rsgView : Bool) (seasonGap : Nat) : Nat := if rsgView then seasonGap else 12

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 15).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 17).take 5 = ["מניחן", "מגת", "לגת", "ומבד", "לבד"]) ∧
    (dormantMonths false g = 12 ∧ dormantMonths true g = g) := by
  refine ⟨by decide, ?_⟩
  simp [dormantMonths]

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 24).take 4 = ["איכא", "בינייהו", "חרפי", "ואפלי"]) ∧
    (dormantMonths true 11 = 11 ∧ dormantMonths false 11 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PressBasketsLeftDormant
