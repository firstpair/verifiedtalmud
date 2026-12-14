import VerifiedTalmud.Catalog
/-! 3:3:3. The first flag marks turning it over, the second the intention to acquire it. Cahana limits the prohibition to one who turned it over to acquire it; for damages there is no difference. Cahana is left unnamed, following the rule for plain Rav Kahana. The first flag marks the owner’s own produce, the second produce he would acquire only by turning it. For damages the one responsible pays; but tithes are given from one’s own and not from another’s. רבי אבין is taken as rabbi-avin-(ravin), the entry carrying the Jerusalem Talmud spelling Rebbi Abun. -/
namespace Talmud.DungTurnedInThePublicDomain
open Catalog

def words : List String := ["תַּמָּן", "תַּנֵּינָן", "הַהוֹפֵךְ", "אֶת", "הַגָּלָל", "בִּרְשוּת", "הָרַבִּים", "וְהוּזָּק", "בָּהֶן", "אַחֵר", "חַיָיב", "בְּנִזְקוֹ.", "תַּנִּי", "וַאֲסוּרִין", "מִשׁוּם", "גֶּזֶל.", "כַּהֲנָא", "אָמַר", "וְהוּא", "שֶׁהָפְכָהּ", "עַל", "מְנָת", "לִזְכוֹת", "בָּהּ.", "אֲבָל", "אִם", "הָפְכָהּ", "עַל", "מְנָת", "שֶׁלֹּא", "לִזְכוֹת", "בָּהּ", "לֹא", "בְּדָא.", "וּלְעִנְיָין", "נְזִיקִין", "לֹא", "בְדָא", "שַׁנְיָיה", "בֵּין", "הָפְכָהּ", "עַל", "מְנָת", "לִזְכוֹת", "בּוֹ", "בֵּין", "שֶׁהָפְכָהּ", "עַל", "מְנָת", "שֶׁלֹּא", "לִזְכוֹת", "בּוֹ", "וְהוּזָּק", "בָּהֶן", "אַחֵר", "חַיָיב", "בְּנִזְקוֹ.", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵן.", "אָמַר", "רִבִּי", "אָבִין", "תַּמָּן", "כְּתִיב", "בַּעַל", "הַבּוֹר", "יְשַׁלֵּם", "בַּעַל", "הַנֶּזֶק", "יְשַׁלֵּם.", "בְּרַם", "הָכָא", "עַשֵּׂר", "תְּעַשֵּׂר", "מִשֶׁלָּךְ", "אַתְּ", "מְעַשֵּׂר", "וְאֵין", "אַתְּ", "מְעַשֵּׂר", "מִשֶּׁל", "אֲחֵרִים."]

abbrev robbery (turned intendAcquire : Bool) := turned && intendAcquire
abbrev ownProduce (owner acquiredByTurning : Bool) := owner && !acquiredByTurning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 62).take 2 = ["רִבִּי", "אָבִין"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 18).take 5 = ["וְהוּא", "שֶׁהָפְכָהּ", "עַל", "מְנָת", "לִזְכוֹת"]) ∧
    (robbery true true = true ∧ robbery true false = false ∧ robbery false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a o : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 74).take 5 = ["עַשֵּׂר", "תְּעַשֵּׂר", "מִשֶׁלָּךְ", "אַתְּ", "מְעַשֵּׂר"]) ∧
    (ownProduce true false = true ∧ ownProduce false a = false ∧ ownProduce o true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.DungTurnedInThePublicDomain
