import VerifiedTalmud.Catalog
/-! 36b:16. Read the prefixed lamed as marking Rav Mesharshiyya as addressee. Leave Ravina’s generation unspecified. Hold the speech formula and title fixed while varying the two names. -/
namespace Talmud.RavinaAddressesMesharshiyya
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרב", "משרשיא"]

abbrev address (fromName toName : String) := decide (words = ["אמר","ליה",fromName,"לרב",toName])

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 3).take 2 = ["לרב", "משרשיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 0).take 5 = ["אמר", "ליה", "רבינא", "לרב", "משרשיא"]) ∧
    (address "רבינא" "משרשיא" = true ∧ address "משרשיא" "רבינא" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : String) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 2).take 3 = ["רבינא", "לרב", "משרשיא"]) ∧
    (address a b = true ↔ "רבינא" = a ∧ "משרשיא" = b) := by
  refine ⟨by decide, ?_⟩
  simp [address, words]

end Talmud.RavinaAddressesMesharshiyya
