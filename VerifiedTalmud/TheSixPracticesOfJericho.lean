import VerifiedTalmud.Catalog
/-! 4:9:1. Follow the mishna’s count by treating cutting and gathering before the omer as a single practice. Absence of protest does not itself express approval. The second list records the dedicated trees, Sabbath windfalls, and vegetable peah. The domain is limited to these six cases. -/
namespace Talmud.TheSixPracticesOfJericho
open Catalog

def words : List String := ["משנה:", "שִׁשָּׁה", "דְבָרִים", "עָשׂוּ", "אַנְשֵׁי", "יְרִיחוֹ", "עַל", "שְׁלשָׁה", "מִיחוּ", "בְיָדָם", "וְעַל", "שְׁלשָׁה", "לֹא", "מִיחוּ", "בְיָדָם.", "אֵילּוּ", "שֶׁלֹּא", "מִיחוּ", "בְיָדָם", "מַרְכִּיבִין", "דְּקָלִים", "כָּל", "הַיּוֹם", "וְכוֹרְכִין", "אֶת", "שְׁמַע", "וְקוֹצְרִין", "וְגוֹדְשִׁין", "לִפְנֵי", "הָעוֹמֶר", "וְלֹא", "מִיחוּ", "בְיָדָן.", "אֵילּוּ", "שֶׁמִּיחוּ", "בְיָדָן", "מַתִּירִין", "בְּגֻמִזִיּוֹת", "שֶׁל", "הֶקְדֵּשׁ", "וְאוֹכְלִין", "מִתַּחַת", "הַנְּשָׁרִים", "בַּשַּׁבָּת", "וְנוֹתְנִין", "פֵּיאָה", "לַיָּרָק", "וּמִיחוּ", "בְיָדָן", "חֲכָמִים:"]

inductive Practice1154 where
  | palms | shema | harvest | dedicated | fallen | vegetables
  deriving DecidableEq
open Practice1154
abbrev unopposed1154 := [palms,shema,harvest]
abbrev opposed1154 := [dedicated,fallen,vegetables]

theorem textualCase  :
    ((words.drop 1).take 14 = ["שִׁשָּׁה", "דְבָרִים", "עָשׂוּ", "אַנְשֵׁי", "יְרִיחוֹ", "עַל", "שְׁלשָׁה", "מִיחוּ", "בְיָדָם", "וְעַל", "שְׁלשָׁה", "לֹא", "מִיחוּ", "בְיָדָם."] ∧
     (words.drop 19).take 14 = ["מַרְכִּיבִין", "דְּקָלִים", "כָּל", "הַיּוֹם", "וְכוֹרְכִין", "אֶת", "שְׁמַע", "וְקוֹצְרִין", "וְגוֹדְשִׁין", "לִפְנֵי", "הָעוֹמֶר", "וְלֹא", "מִיחוּ", "בְיָדָן."]) ∧
    (unopposed1154.length + opposed1154.length = 6 ∧ unopposed1154.length = opposed1154.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Practice1154) :
    ((words.drop 33).take 17 = ["אֵילּוּ", "שֶׁמִּיחוּ", "בְיָדָן", "מַתִּירִין", "בְּגֻמִזִיּוֹת", "שֶׁל", "הֶקְדֵּשׁ", "וְאוֹכְלִין", "מִתַּחַת", "הַנְּשָׁרִים", "בַּשַּׁבָּת", "וְנוֹתְנִין", "פֵּיאָה", "לַיָּרָק", "וּמִיחוּ", "בְיָדָן", "חֲכָמִים:"]) ∧
    (p ∈ opposed1154 ↔ p ∉ unopposed1154) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheSixPracticesOfJericho
