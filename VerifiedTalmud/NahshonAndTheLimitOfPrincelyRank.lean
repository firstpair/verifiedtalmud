import VerifiedTalmud.Catalog
/-! 3:2:19. Nahshon is the proposed example. Both citations close with the same words for the Lord his God. Among leaders the analogy excludes precisely those with a human superior. -/
namespace Talmud.NahshonAndTheLimitOfPrincelyRank
open Catalog

def words : List String := ["נָשִׂיא.", "יָכוֹל", "נְשִׂיא", "שְׁבָטִים", "כְּנַחְשׁוֹן.", "תַּלְמוּד", "לוֹמַר", "וְעָשָׂה", "אַחַת", "מִכָּל", "מִצְוֹת", "יְי", "אֱלֹהָיו.", "וְּלְהַלָּן", "הוּא", "אוֹמֵר", "לְמַעַן", "יִלְמַד", "לְיִרְאָה", "אֶת", "יְי", "אֱלֹהָיו.", "אֱלֹהָיו", "לִגְזֵירָה", "שָׁוָה.", "מָה", "אֱלֹהָיו", "שֶׁנֶּאֱמַר", "לְהַלָּן", "נָשִׂיא", "שֶׁאֵין", "עַל", "גַּבָּיו", "אֶלָּא", "אֱלֹהָיו.", "אף", "אֱלֹהָיו", "שֶׁנֶּאֱמַר", "כָּאן", "נָשִׂיא", "שֶׁאֵין", "עַל", "גַּבָּיו", "אֶלָּא", "אֱלֹהָיו."]

abbrev close379 := ((words.drop 11).take 2, (words.drop 20).take 2)
abbrev prince379 (leader humanSuperior : Bool) := leader && !humanSuperior

def inPassage (p : Person) : Bool :=
  if p = «nachshon-ben-aminadav» then decide ((words.drop 4).take 1 = ["כְּנַחְשׁוֹן."]) else
  false

theorem textualCase  :
    (inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 1).take 4 = ["יָכוֹל", "נְשִׂיא", "שְׁבָטִים", "כְּנַחְשׁוֹן."] ∧
     (words.drop 22).take 3 = ["אֱלֹהָיו", "לִגְזֵירָה", "שָׁוָה."]) ∧
    (close379.1 = ["יְי","אֱלֹהָיו."] ∧ close379.1 = close379.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 35).take 10 = ["אף", "אֱלֹהָיו", "שֶׁנֶּאֱמַר", "כָּאן", "נָשִׂיא", "שֶׁאֵין", "עַל", "גַּבָּיו", "אֶלָּא", "אֱלֹהָיו."]) ∧
    (prince379 true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NahshonAndTheLimitOfPrincelyRank
