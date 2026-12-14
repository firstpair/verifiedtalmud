import VerifiedTalmud.Catalog
/-! 9:5:22. The second flag records that the children are “taught of the Lord,” as the verse says. Once in each half of the verse. -/
namespace Talmud.ScholarsIncreasePeace
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אֶלְעָזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינָא", "תַּלְמִידֵי", "חֲכָמִים", "מַרְבִּים", "שָָׁלוֹם", "בָּעוֹלָם.", "מַה", "טַעַם", "וְכָל", "בָּנַיִיךְ", "לִמּוּדֵי", "יי", "וְרַב", "שָׁלוֹם", "בָּנָיִיךְ."]

abbrev peaceGrows (scholars taught : Bool) := scholars && taught
abbrev mentions (verseHalves : Nat) (perHalf : Nat) : Nat := verseHalves * perHalf

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רִבִּי", "אֶלְעָזָר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 4).take 2 = ["רִבִּי", "חֲנִינָא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 4 = ["תַּלְמִידֵי", "חֲכָמִים", "מַרְבִּים", "שָָׁלוֹם"]) ∧
    (peaceGrows s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 13).take 3 = ["וְכָל", "בָּנַיִיךְ", "לִמּוּדֵי"]) ∧
    (mentions 2 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScholarsIncreasePeace
