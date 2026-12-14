import VerifiedTalmud.Catalog
/-! 8b:17. Rabban Gamliel extends the time to dawn; the inputs are the hours of dawn and of midnight. The halakha follows Rabban Gamliel, so the last hour is dawn, which is after midnight. -/
namespace Talmud.ShemaUntilDawnAsRabbanGamliel
open Catalog

def words : List String := ["רבן", "גמליאל", "אומר", "וכו':", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר\"ג"]

abbrev lastHour (followsGamliel : Bool) (dawn midnight : Nat) := if followsGamliel then dawn else midnight

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 0).take 3 = ["רבן", "גמליאל", "אומר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 2 = ["שמואל", "הלכה"]) else
  false

theorem textualCase (d m : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["רבן", "גמליאל", "אומר"]) ∧
    (lastHour true d m = d) := by
  refine ⟨by decide, ?_⟩
  simp [lastHour]

theorem consequence (d m : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה"]) ∧
    (m < d → lastHour true d m > m) := by
  refine ⟨by decide, ?_⟩
  simp [lastHour]

end Talmud.ShemaUntilDawnAsRabbanGamliel
