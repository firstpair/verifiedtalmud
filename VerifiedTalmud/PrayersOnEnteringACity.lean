import VerifiedTalmud.Catalog
/-! 54a:5. The input marks Ben Azzai’s view. The first view has two prayers, one on entering and one on leaving. Ben Azzai requires four, two on entering and two on leaving: thanks for the past and a plea for the future. -/
namespace Talmud.PrayersOnEnteringACity
open Catalog

def words : List String := ["הנכנס", "לכרך", "מתפלל", "שתים", "אחת", "בכניסתו", "ואחת", "ביציאתו", "בן", "עזאי", "אומר", "ארבע", "שתים", "בכניסתו", "ושתים", "ביציאתו", "נותן", "הודאה", "על", "שעבר", "וצועק", "על", "העתיד"]

abbrev prayers (benAzzai : Bool) : Nat := if benAzzai then 4 else 2
abbrev perPassage (total : Nat) : Nat := total / 2

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 8).take 2 = ["בן", "עזאי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 2).take 6 = ["מתפלל", "שתים", "אחת", "בכניסתו", "ואחת", "ביציאתו"]) ∧
    (prayers false = 2 ∧ perPassage (prayers false) = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 8).take 8 = ["בן", "עזאי", "אומר", "ארבע", "שתים", "בכניסתו", "ושתים", "ביציאתו"]) ∧
    (prayers true = 4 ∧ perPassage (prayers true) = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayersOnEnteringACity
