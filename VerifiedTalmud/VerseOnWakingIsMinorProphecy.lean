import VerifiedTalmud.Catalog
/-! 55b:19. The first flag marks that he has just risen in the morning, the second that a verse came into his mouth unbidden. Rabbi Yoḥanan speaks of a verse that comes on rising; either flag alone is not his case. -/
namespace Talmud.VerseOnWakingIsMinorProphecy
open Catalog

def words : List String := ["א\"ר", "יוחנן", "השכים", "ונפל", "לו", "פסוק", "לתוך", "פיו", "הרי", "זו", "נבואה", "קטנה"]

abbrev minorProphecy (onWaking verseCame : Bool) : Bool := onWaking && verseCame

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["השכים", "ונפל", "לו", "פסוק", "לתוך", "פיו"]) ∧
    (minorProphecy true true = true ∧ minorProphecy false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 4 = ["הרי", "זו", "נבואה", "קטנה"]) ∧
    (minorProphecy a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VerseOnWakingIsMinorProphecy
