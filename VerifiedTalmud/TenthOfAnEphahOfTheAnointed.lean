import VerifiedTalmud.Catalog
/-! 3:2:28. The first flag marks that he transgressed, the second that he brought the offering. Once brought it is valid, whatever the first flag. A tenth of an ephah: of ten tenths, one. -/
namespace Talmud.TenthOfAnEphahOfTheAnointed
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "עָבַר", "וְהֵבִיא", "עֲשִׂירִית", "הָאֵיפָה", "שֶׁלּוֹ", "כָשֵׁר."]

abbrev offeringValid (transgressed brought : Bool) : Bool := brought && (transgressed || brought)
abbrev tenth (ephah : Nat) : Nat := ephah / 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 2 = ["עָבַר", "וְהֵבִיא"]) ∧
    (offeringValid t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 2 = ["עֲשִׂירִית", "הָאֵיפָה"]) ∧
    (e = 10 → tenth e = 1) := by
  refine ⟨by decide, ?_⟩
  unfold tenth
  omega

end Talmud.TenthOfAnEphahOfTheAnointed
