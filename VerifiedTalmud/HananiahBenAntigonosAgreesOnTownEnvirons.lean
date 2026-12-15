import VerifiedTalmud.Catalog
/-! 4:6:2. He disagrees with the rabbis about the cubits; the Jerusalem Talmud spells him חנניה, and the catalog entry rabbi-hanina-b-antigonos is taken to be the same Tanna. The flag marks the question of the cubits. About the environs of towns he agrees with them, so in that matter there is no dispute. -/
namespace Talmud.HananiahBenAntigonosAgreesOnTownEnvirons
open Catalog

def words : List String := ["הלכה:", "פיס׳.", "הָיוּ", "שְׁנַיִם.", "מִקְצָת", "אַמּוֹתָיו", "שֶׁלָּזֶה", "כול׳.", "אַף", "עַל", "גַּב", "דְּרִבִּי", "חֲנַנָיָה", "בֶּן", "אַנְטִיגֳנֹס", "פְּלִיג", "עַל", "רַבָּנִין", "בָּאַמּוֹת.", "מוֹדֶה", "הוּא", "הָכָא", "בְּעִיבּוּרֵי", "עֲיָירוֹת."]

abbrev disagrees (p : Person) (aboutCubits : Bool) : Bool := decide (p = «rabbi-hanina-b-antigonos») && aboutCubits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((words.drop 11).take 4 = ["דְּרִבִּי", "חֲנַנָיָה", "בֶּן", "אַנְטִיגֳנֹס"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 15).take 4 = ["פְּלִיג", "עַל", "רַבָּנִין", "בָּאַמּוֹת."]) ∧
    (disagrees «rabbi-hanina-b-antigonos» c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 19).take 5 = ["מוֹדֶה", "הוּא", "הָכָא", "בְּעִיבּוּרֵי", "עֲיָירוֹת."]) ∧
    (disagrees «rabbi-hanina-b-antigonos» false = false ∧ disagrees «rabbi-hanina-b-antigonos» true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HananiahBenAntigonosAgreesOnTownEnvirons
