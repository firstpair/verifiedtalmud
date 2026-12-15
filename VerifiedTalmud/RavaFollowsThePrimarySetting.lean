import VerifiedTalmud.Catalog
/-! 117b:16. Prayer alone and public kiddush each exhibit the reverse of the ordinary setting. The flag records a public setting. The primary setting is communal for prayer and individual for kiddush. The examples leave these defaults distinct. -/
namespace Talmud.RavaFollowsThePrimarySetting
open Catalog

def words : List String := ["ולא", "היא", "צלותא", "ביחיד", "מי", "ליתיה", "וקידושא", "ברבים", "מי", "ליתיה", "ורבא", "סבר", "זיל", "בתר", "עיקר"]

inductive Rite where | prayer | kiddush deriving DecidableEq
abbrev primarilyPublic (r : Rite) := decide (r = .prayer)
abbrev examples := [(Rite.prayer,false),(Rite.kiddush,true)]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 1 = ["ורבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["צלותא", "ביחיד", "מי", "ליתיה", "וקידושא", "ברבים", "מי", "ליתיה"]) ∧
    (examples.all (fun e => e.2 != primarilyPublic e.1) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["ורבא", "סבר", "זיל", "בתר", "עיקר"]) ∧
    (primarilyPublic .prayer = true ∧ primarilyPublic .kiddush = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaFollowsThePrimarySetting
