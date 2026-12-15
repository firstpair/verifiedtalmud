import VerifiedTalmud.Catalog
/-! 15b:7. The first flag marks that the material comes from sand, the second that the vessel is glass. Rabbi Yoḥanan in the name of Reish Lakish: since glass is made from sand, the Sages equated it with earthenware. Earthenware has no purification in a ritual bath, yet the mishna speaks of what interposes in glass vessels, so glass can be immersed; it is therefore not fully like earthenware. -/
namespace Talmud.GlassMadeFromSand
open Catalog

def words : List String := ["כלי", "זכוכית", "מ\"ט", "גזור", "בהו", "רבנן", "טומאה", "א\"ר", "יוחנן", "אמר", "ר\"ל", "הואיל", "ותחלת", "ברייתן", "מן", "החול", "שוינהו", "רבנן", "ככלי", "חרס", "אלא", "מעתה", "לא", "תהא", "להן", "טהרה", "במקוה", "אלמה", "תנן", "ואלו", "חוצצין", "בכלים", "הזפת", "והמור", "בכלי", "זכוכית"]

abbrev likeEarthenware (fromSand glass : Bool) : Bool := fromSand && glass
abbrev immersible (glassVessel fullyEarthenware : Bool) : Bool := glassVessel && !fullyEarthenware

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 9 = ["הואיל", "ותחלת", "ברייתן", "מן", "החול", "שוינהו", "רבנן", "ככלי", "חרס"]) ∧
    (likeEarthenware s g = true ↔ s = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 29).take 7 = ["ואלו", "חוצצין", "בכלים", "הזפת", "והמור", "בכלי", "זכוכית"]) ∧
    (immersible true false = true ∧ immersible true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GlassMadeFromSand
