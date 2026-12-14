import VerifiedTalmud.Catalog
/-! 53a:9. Compare the two categories in the teaching before Rabbi Abbahu’s attribution. Changing both the type of year and the vegetable source preserves the result. For a known garden and field sample, the ordered results uniquely distinguish the sabbatical year from an ordinary one. -/
namespace Talmud.GardenFieldVow
open Catalog

def words : List String := ["הנודר", "מן", "הירק", "בשאר", "שני", "שבוע", "אסור", "בירקות", "הגינה", "ומותר", "בירקות", "השדה", "ובשביעית", "אסור", "בירקות", "השדה", "ומותר", "בירקות", "הגינה", "אמר", "רבי", "אבהו", "משום", "רבי", "חנינא", "בן", "גמליאל"]

abbrev barred (seventh garden : Bool) := if seventh then !garden else garden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 21).take 1 = ["אבהו"]) else
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 24).take 1 = ["חנינא"]) else
  false

theorem textualCase (y g z h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 3).take 9 = ["בשאר", "שני", "שבוע", "אסור", "בירקות", "הגינה", "ומותר", "בירקות", "השדה"] ∧
     (words.drop 12).take 7 = ["ובשביעית", "אסור", "בירקות", "השדה", "ומותר", "בירקות", "הגינה"]) ∧
    (barred y g = barred z h ↔ (y = z ↔ g = h)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases g <;> cases z <;> cases h <;> decide

theorem consequence (y z : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 0).take 3 = ["הנודר", "מן", "הירק"]) ∧
    ((barred y true = barred z true ∧ barred y false = barred z false) ↔ y = z) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases z <;> decide

end Talmud.GardenFieldVow
