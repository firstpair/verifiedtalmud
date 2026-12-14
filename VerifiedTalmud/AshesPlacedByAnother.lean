import VerifiedTalmud.Catalog
/-! 2:1:5. A true flag marks abasement at the hand of another. The saying only denies equivalence and gives no measure. Two acts count as alike only when both are self-imposed or both come from another. -/
namespace Talmud.AshesPlacedByAnother
open Catalog

def words : List String := ["וּבְרֹאשׁ", "הַנָּשִׂיא.", "אָמַר", "רִבִּי", "תַחְלִיפָא", "קַיְסָרִיָּא.", "כְּדֵי", "לְפַרְסְמוֹ.", "לֹא", "דוֹמֶה", "הַמִּתְבַּזֶּה", "מֵעַצְמוֹ", "לַמִּתְבַּזֶּה", "מֵאַחֵר."]

abbrev sameShame (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tahlifa-from-caesarea» then decide ((words.drop 4).take 2 = ["תַחְלִיפָא", "קַיְסָרִיָּא."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-tahlifa-from-caesarea» = true ∧
     (words.drop 8).take 6 = ["לֹא", "דוֹמֶה", "הַמִּתְבַּזֶּה", "מֵעַצְמוֹ", "לַמִּתְבַּזֶּה", "מֵאַחֵר."]) ∧
    (sameShame true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-tahlifa-from-caesarea» = true ∧
     (words.drop 0).take 2 = ["וּבְרֹאשׁ", "הַנָּשִׂיא."]) ∧
    (sameShame a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AshesPlacedByAnother
