import VerifiedTalmud.Catalog
/-! 10a:16–17. The first flag marks that the baraita concerns death, the second that Rabbi differs about damage. Restricting it to death makes it hold for everyone. If the baraita concerned damage (first flag false), it would agree with Rabbi only if he did not differ about damage. Rabbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.DeathFromAPitByEveryone
open Catalog

def paragraph16 : List String := ["רב", "פפא", "אמר", "למיתה", "ודברי", "הכל"]
def paragraph17 : List String := ["איכא", "דאמרי", "לימא", "דלא", "כרבי", "אמר", "רב", "פפא", "למיתה", "ודברי", "הכל"]

def words : List String := paragraph16 ++ paragraph17
abbrev unanimous (forDeath rabbiDiffersOnDamage : Bool) : Bool := forDeath || !rabbiDiffersOnDamage

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rabi» then decide ((words.drop 9).take 2 = ["דלא", "כרבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["רב", "פפא", "אמר", "למיתה", "ודברי", "הכל"]) ∧
    (unanimous true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 8).take 3 = ["לימא", "דלא", "כרבי"]) ∧
    (unanimous false r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DeathFromAPitByEveryone
