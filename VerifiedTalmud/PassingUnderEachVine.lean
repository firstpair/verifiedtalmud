import VerifiedTalmud.Catalog
/-! 7:6:4. The first flag selects Samuel’s reading against Rebbi Joḥanan’s; the second says the branch passes under each vine; the third that it lies within ten handbreadths of the vine’s airspace. Samuel is taken as the Amora Shmuel. The Mishnah deals with the airspace within ten handbreadths. -/
namespace Talmud.PassingUnderEachVine
open Catalog

def words : List String := ["שְׁמוּאֵל", "אָמַר", "בְּמַעֲבִיר", "תַּחַת", "כָּל", "גֶּפֶן", "וַגֶּפֶן.", "אָמַר", "רִבִּי", "יוֹחָנָן", "לַאֲוֵיר", "עֲשָׂרָה", "הִיא", "מַתְנִיתָא."]

abbrev mishnaCase (samuelReading underEachVine withinTen : Bool) := cond samuelReading underEachVine withinTen

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["שְׁמוּאֵל", "אָמַר", "בְּמַעֲבִיר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 4 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "לַאֲוֵיר"]) else
  false

theorem textualCase (u w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["שְׁמוּאֵל", "אָמַר", "בְּמַעֲבִיר", "תַּחַת", "כָּל", "גֶּפֶן", "וַגֶּפֶן."]) ∧
    (mishnaCase true u w = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases w <;> decide

theorem consequence (u w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["לַאֲוֵיר", "עֲשָׂרָה", "הִיא", "מַתְנִיתָא."]) ∧
    (mishnaCase false u w = w) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases w <;> decide

end Talmud.PassingUnderEachVine
