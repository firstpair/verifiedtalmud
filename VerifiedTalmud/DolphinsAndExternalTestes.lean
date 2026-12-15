import VerifiedTalmud.Catalog
/-! 8a:1–2. The first flag marks the dulfanin, the second a creature of the sea. They reproduce like people, and Rav Yehuda identifies them as “sons of the sea”. Plain Rav Yehuda is rav-yehudah-b-yechezkel. The first flag marks a male whose testicles are external, the second a species that lays eggs. Where they are external the female gives birth; where internal, she lays eggs. -/
namespace Talmud.DolphinsAndExternalTestes
open Catalog

def paragraph1 : List String := ["הדולפנין", "פרין", "ורבין", "כבני", "אדם", "מאי", "דולפנין", "אמר", "רב", "יהודה", "בני", "ימא"]
def paragraph2 : List String := ["כל", "שביציו", "מבחוץ", "מוליד", "וכל", "שבפנים", "מטיל", "ביצים"]

def words : List String := paragraph1 ++ paragraph2
abbrev reproducesLikeHumans (isDulfanin seaCreature : Bool) : Bool := isDulfanin && seaCreature
abbrev bearsLive (externalTestes laysEggs : Bool) : Bool := externalTestes && !laysEggs

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 5 = ["הדולפנין", "פרין", "ורבין", "כבני", "אדם"]) ∧
    (reproducesLikeHumans true s = s ∧ reproducesLikeHumans false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 4 = ["כל", "שביציו", "מבחוץ", "מוליד"]) ∧
    (bearsLive true false = true ∧ bearsLive false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DolphinsAndExternalTestes
