import VerifiedTalmud.Catalog
/-! 4:2:5. Abun’s first explanation concerns wealth relative to the Creator. The alternative understands personal deprivation. Assume one donated meal per fast and a constant meal cost. The text specifies no absolute price. -/
namespace Talmud.AbunsReadingsOfPoverty
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אָבִין", "מַהוּ", "בְעֳנְיִי", "שֶׁאֵין", "עֲשִׁירוּת", "לִפְנֵי", "מִי", "שֶׁאָמַר", "וְהָיָה", "הָעוֹלָם.", "דָּבָר", "אַחֵר", "בְּעוֹנְיִי", "בְּעִינּוּי", "שֶׁהָיָה", "מִתְעַנֶּה", "וּמַקְדִּישׁ", "סְעוּדָתוֹ", "לַשָּׁמַיִם."]

inductive Sense where | relativeWealth | deprivation deriving DecidableEq
abbrev readings := [Sense.relativeWealth,.deprivation]
abbrev gift (days mealCost : Nat) := days * mealCost

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 1).take 2 = ["רִבִּי", "אָבִין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 3).take 9 = ["מַהוּ", "בְעֳנְיִי", "שֶׁאֵין", "עֲשִׁירוּת", "לִפְנֵי", "מִי", "שֶׁאָמַר", "וְהָיָה", "הָעוֹלָם."] ∧
     (words.drop 12).take 4 = ["דָּבָר", "אַחֵר", "בְּעוֹנְיִי", "בְּעִינּוּי"]) ∧
    (readings.head? = some .relativeWealth ∧ readings.getLast? = some .deprivation) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n c : Nat) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 16).take 5 = ["שֶׁהָיָה", "מִתְעַנֶּה", "וּמַקְדִּישׁ", "סְעוּדָתוֹ", "לַשָּׁמַיִם."]) ∧
    (gift (n+1) c = gift n c + c) := by
  refine ⟨by decide, ?_⟩
  simp [gift, Nat.add_mul]

end Talmud.AbunsReadingsOfPoverty
