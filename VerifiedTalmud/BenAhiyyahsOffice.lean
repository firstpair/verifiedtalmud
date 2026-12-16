import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5:1:11. The passage assigns him the priests’ digestive complaints. The named official is distinct from Aḥiyya of the libations. The two clauses contrast beneficial and harmful wine using the same final word. -/
namespace Talmud.BenAhiyyahsOffice
open Catalog

def words : List String := ["בֶּן", "אֲחִיָיה", "עַל", "חוֹלֵי", "מֵיעַיִם.", "עַל", "יְדֵי", "שֶׁהָיוּ", "הַכֹּהֲנִים", "מְהַלְּכִין", "יְחֵיפִים", "עַל", "הָרִצְפָּה", "וְהָיוּ", "אוֹכְלִין", "בָּשָׂר", "וְשׁוֹתִין", "מַיִם", "הָיוּ", "בָאִין", "לִידֵי", "חוֹלֵי", "מֵיעַיִם.", "וַהֲוָה", "יְדַע", "אֲהֵיי", "דֵין", "חֲמַר", "טַב", "לִמְעַיָיא.", "וְהֵיי", "דֵין", "חֲמַר", "סְמַס", "לִמְעַיָיא."]

abbrev duty105 := (words.drop 2).take 3
abbrev contrast105 := words.reverse.take 9

def inPassage (p : Person) : Bool :=
  if p = «ben-ahiyya-shekalim» then decide ((words.drop 0).take 2 = ["בֶּן", "אֲחִיָיה"]) else
  false

theorem textualCase  :
    (inPassage «ben-ahiyya-shekalim» = true ∧
     (words.drop 0).take 5 = ["בֶּן", "אֲחִיָיה", "עַל", "חוֹלֵי", "מֵיעַיִם."]) ∧
    (duty105.drop 1 = (words.drop 21).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ben-ahiyya-shekalim» = true ∧
     (words.drop 25).take 5 = ["אֲהֵיי", "דֵין", "חֲמַר", "טַב", "לִמְעַיָיא."] ∧
     (words.drop 30).take 5 = ["וְהֵיי", "דֵין", "חֲמַר", "סְמַס", "לִמְעַיָיא."]) ∧
    (contrast105[0]? = contrast105[5]? ∧ contrast105[1]? ≠ contrast105[6]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenAhiyyahsOffice
