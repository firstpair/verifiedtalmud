import VerifiedTalmud.Catalog
/-! 122b:15–16. The flags mark a soft skin and Rabbi Yehuda’s method of following the texture. The tanna follows Rabbi Yehuda: a skin counts as flesh when it is soft. The flags mark the lizard and the other three creatures whose skin is soft. Both agree on the gecko, the desert monitor and the skink; they differ only over the lizard’s skin. -/
namespace Talmud.LizardSkinTexture
open Catalog

def paragraph15 : List String := ["אמר", "רב", "ששת", "בריה", "דרב", "אידי", "תנא", "דידן", "סבר", "לה", "כר'", "יהודה", "דאזיל", "בתר", "גישתא"]
def paragraph16 : List String := ["ובגישתא", "דהלטאה", "קמיפלגי:"]

def words : List String := paragraph15 ++ paragraph16
abbrev skinLikeFlesh (soft yehudaMethod : Bool) := soft && yehudaMethod
abbrev disputed (lizard otherThree : Bool) := lizard && !otherThree

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet-b-rav-idi» then decide ((words.drop 1).take 5 = ["רב", "ששת", "בריה", "דרב", "אידי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["יהודה", "דאזיל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 3 = ["דאזיל", "בתר", "גישתא"]) ∧
    (skinLikeFlesh true true = true ∧ skinLikeFlesh false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 2 = ["ובגישתא", "דהלטאה"]) ∧
    (disputed true false = true ∧ disputed l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LizardSkinTexture
