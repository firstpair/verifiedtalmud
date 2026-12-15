import VerifiedTalmud.Catalog
/-! 4:3:9. On the seventh day of the festival the altar was circled seven times. Rebbi Aḥa: they recall Jericho, circled seven times on the seventh day. -/
namespace Talmud.SevenCircuitsInMemoryOfJericho
open Catalog

def words : List String := ["אוֹתוֹ", "הַיּוֹם", "מַקִּיפִין", "אֶת", "הַמִּזְבֵּחַ", "שֶׁבַע", "פְּעָמִים.", "אָמַר", "רִבִּי", "אָחָא.", "זֵיכֶר", "לִירִיחוֹ."]

abbrev circuits : Nat := 7
abbrev remembers (sage : Person) (n : Nat) : Bool := decide (sage = «rav-aha») && decide (n = 7)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 7).take 3 = ["אָמַר", "רִבִּי", "אָחָא."]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     (words.drop 2).take 4 = ["מַקִּיפִין", "אֶת", "הַמִּזְבֵּחַ", "שֶׁבַע"]) ∧
    (circuits = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     (words.drop 7).take 4 = ["אָמַר", "רִבִּי", "אָחָא.", "זֵיכֶר"]) ∧
    (remembers «rav-aha» circuits = true ∧ remembers «rav-aha» 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenCircuitsInMemoryOfJericho
