import VerifiedTalmud.Catalog
/-! 2:3:1. Compare the three proposed uses under another person’s store. Only baking and dyeing change status when the stored goods are wine. The artisan sells in the market. Among these four noise sources, customer traffic is singled out as grounds for the stated objection. -/
namespace Talmud.TradesBeneathAStoreAndNoiseInACourt
open Catalog

def words : List String := ["משנה:", "לֹא", "יִפְתַּח", "אָדָם", "חֲנוּת", "שֶׁל", "נַחְתּוֹמִין", "וְשֶׁל", "צַבָּעִין", "תַּחַת", "אוֹצָרוֹ", "שֶׁל", "חֲבֵירוֹ", "וְלֹא", "רֶפֶת", "בָּקָר.", "בֶּאֱמֶת", "בַּיַּיִן", "הִתִּירוּ", "אֲבָל", "לֹא", "רֶפֶת", "בָּקָר.", "חֲנוּת", "שֶׁבֶּחָצֵר", "יָכוֹל", "הוּא", "לְמַחוֹת", "בְּיָדוֹ", "וְלוֹמַר", "לוֹ", "אֵינִי", "יָכוֹל", "לִישַׁן", "מִקּוֹל", "הַנִּכְנָסִין", "וּמִקּוֹל", "הַיּוֹצְאִם.", "עוֹשֶׂה", "כֵלִים", "יוֹצֵא", "וּמוֹכֵר", "בְּתוֹךְ", "הַשּׁוּק", "אֲבָל", "אֵינוֹ", "יָכוֹל", "לְמַחוֹת", "בְּיָדוֹ", "וְלוֹמַר", "לוֹ", "אֵינִי", "יָכוֹל", "לִישַׁן", "מִקּוֹל", "הַפַּטִּישׁ", "וְלֹא", "מִקּוֹל", "הָרֵחַיִּם", "וְלֹא", "מִקּוֹל", "הַתִּינּוֹקוֹת."]

inductive Trade995 where
  | baker | dyer | barn
  deriving DecidableEq
open Trade995
abbrev allow995 (t : Trade995) (wine : Bool) := wine && decide (t ≠ barn)
inductive Noise995 where
  | customers | hammer | mill | children
  deriving DecidableEq
open Noise995
def object995 : Noise995 → Bool
  | customers => true
  | _ => false

theorem textualCase (t : Trade995) :
    ((words.drop 1).take 15 = ["לֹא", "יִפְתַּח", "אָדָם", "חֲנוּת", "שֶׁל", "נַחְתּוֹמִין", "וְשֶׁל", "צַבָּעִין", "תַּחַת", "אוֹצָרוֹ", "שֶׁל", "חֲבֵירוֹ", "וְלֹא", "רֶפֶת", "בָּקָר."] ∧
     (words.drop 16).take 7 = ["בֶּאֱמֶת", "בַּיַּיִן", "הִתִּירוּ", "אֲבָל", "לֹא", "רֶפֶת", "בָּקָר."]) ∧
    (allow995 t true ≠ allow995 t false ↔ t = baker ∨ t = dyer) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (n : Noise995) :
    ((words.drop 34).take 4 = ["מִקּוֹל", "הַנִּכְנָסִין", "וּמִקּוֹל", "הַיּוֹצְאִם."] ∧
     (words.drop 54).take 8 = ["מִקּוֹל", "הַפַּטִּישׁ", "וְלֹא", "מִקּוֹל", "הָרֵחַיִּם", "וְלֹא", "מִקּוֹל", "הַתִּינּוֹקוֹת."]) ∧
    (object995 n = false ↔ n = hammer ∨ n = mill ∨ n = children) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TradesBeneathAStoreAndNoiseInACourt
