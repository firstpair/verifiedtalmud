import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:3:3. Rabbi Ammi specifies a peace offering. Rav has it used for the altar’s supplementary offerings. In this two-opinion model, the suggestion of a peace offering identifies Rabbi Ammi. -/
namespace Talmud.FestivalAnimalDestinations
open Catalog

def words : List String := ["פְּשִׁיטָא", "שֶׁהוּא", "מַקְרִיב", "שְׁלָמִים.", "רִבִּי", "אִימִּי", "אָמַר", "מַקְרִיב", "שְׁלָמִים.", "רַב", "אָמַר", "מְקֵיצִין", "בָּהֶן", "אֶת", "הַמִּזְבֵּחַ.", "רִבִּי", "זְעִירָא", "בָּעֵי.", "יָחִיד", "שֶׁנִּתְעָצֵל", "וְלֹא", "בָא", "מֵבִיא", "גְדִי", "וְקַרְנָיו", "מְצוּפּוֹת", "כֶּסֶף."]

def destination (p : Person) := if p = «rabbi-ammi» then some "שלמים" else if p = «rav» then some "קיץ" else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 4).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rav» then decide ((words.drop 9).take 1 = ["רַב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 15).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase  :
    (participant «rav-zera» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 11 = ["רִבִּי", "אִימִּי", "אָמַר", "מַקְרִיב", "שְׁלָמִים.", "רַב", "אָמַר", "מְקֵיצִין", "בָּהֶן", "אֶת", "הַמִּזְבֵּחַ."]) ∧
    (destination «rabbi-ammi» = some "שלמים" ∧ destination «rav» = some "קיץ" ∧ destination «rabbi-ammi» ≠ destination «rav»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (participant «rav-zera» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["פְּשִׁיטָא", "שֶׁהוּא", "מַקְרִיב", "שְׁלָמִים."]) ∧
    (destination p = some "שלמים" ↔ p = «rabbi-ammi»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold destination
  split <;> simp_all

end Talmud.FestivalAnimalDestinations
