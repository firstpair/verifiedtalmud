import VerifiedTalmud.Catalog
/-! 2:2:4. Restrict the comparison to the two findings on her cloth in the mishna. Record the definite sin offering first and the provisional guilt offering second. For these two cases, replacing certainty with doubt changes which sacrifice applies. Exactly one of the two duties is present in each case. -/
namespace Talmud.TwoOfferingsAfterDelayedDiscovery
open Catalog

def words : List String := ["וּפְטוּרִין", "מִן", "הַקָּרְבָּן.", "וּפְטוּרִין", "מִן", "הַחַטָּאת", "וְחַיָיבִין", "בְּאָשָׁם", "תָלוּי."]

def context2s2p1 : List String := ["משנה:", "נִמְצָא", "עַל", "שֶׁלּוֹ", "טְמֵאִין", "וְחַיָיבִין", "בְּקָרְבָּן.", "נִמְצָא", "עַל", "שֶׁלָּהּ", "אֶוְותֵיאוֹס", "טְמֵאִין", "וְחַיָיבִין", "בְּקָרְבָּן.", "נִמְצָא", "עַל", "שֶׁלָּהּ", "לְאַחַר", "זְמָן", "טְמֵאִין", "בְּסָפֵק", "וּפְטוּרִין", "מִן", "הַקָּרְבָּן."]
def required (immediate : Bool) := (immediate, !immediate)

theorem textualCase (immediate : Bool) :
    ((words.drop 0).take 3 = ["וּפְטוּרִין", "מִן", "הַקָּרְבָּן."] ∧
     (words.drop 3).take 3 = ["וּפְטוּרִין", "מִן", "הַחַטָּאת"]) ∧
    (((context2s2p1.drop 7).take 7 = ["נִמְצָא", "עַל", "שֶׁלָּהּ", "אֶוְותֵיאוֹס", "טְמֵאִין", "וְחַיָיבִין", "בְּקָרְבָּן."] ∧ (context2s2p1.drop 14).take 10 = ["נִמְצָא", "עַל", "שֶׁלָּהּ", "לְאַחַר", "זְמָן", "טְמֵאִין", "בְּסָפֵק", "וּפְטוּרִין", "מִן", "הַקָּרְבָּן."]) ∧ ((required immediate).1 = false ↔ immediate = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases immediate <;> decide

theorem consequence (immediate : Bool) :
    ((words.drop 3).take 6 = ["וּפְטוּרִין", "מִן", "הַחַטָּאת", "וְחַיָיבִין", "בְּאָשָׁם", "תָלוּי."]) ∧
    (((context2s2p1.drop 7).take 7 = ["נִמְצָא", "עַל", "שֶׁלָּהּ", "אֶוְותֵיאוֹס", "טְמֵאִין", "וְחַיָיבִין", "בְּקָרְבָּן."] ∧ (context2s2p1.drop 14).take 10 = ["נִמְצָא", "עַל", "שֶׁלָּהּ", "לְאַחַר", "זְמָן", "טְמֵאִין", "בְּסָפֵק", "וּפְטוּרִין", "מִן", "הַקָּרְבָּן."]) ∧ ((required immediate).1 ≠ (required immediate).2 ∧ ((required immediate).2 = true ↔ immediate = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases immediate <;> decide

end Talmud.TwoOfferingsAfterDelayedDiscovery
