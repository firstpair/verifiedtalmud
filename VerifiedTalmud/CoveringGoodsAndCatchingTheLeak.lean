import VerifiedTalmud.Catalog
/-! 5:1:1. The repeated extension adds both kinds of jug to the produce case. Lowering produce and catching water are distinct actions. The opening expressly allows lowering produce on the festival. The closing allows putting a vessel under a leak on Shabbat. Classify the two acts without inferring prohibitions on other days. -/
namespace Talmud.CoveringGoodsAndCatchingTheLeak
open Catalog

def words : List String := ["משנה:", "מַשִּׁילִין", "פֵּירוֹת", "דֶּרֶךְ", "אֲרוּבָּה", "בְּיוֹם", "טוֹב.", "וּמְכַסִּין", "אֶת", "הַפֵּירוֹת", "בַּכֵּלִים", "מִפְּנֵי", "הַדֶּלֶף.", "וְכֵן", "כַּדֵּי", "יַיִן", "וְכֵן", "כַּדֵּי", "שֶׁמֶן.", "וְנוֹתְנִין", "כְּלִי", "תַּחַת", "הַדֶּלֶף", "בַּשַּׁבָּת:"]

inductive Action1012 where
  | lowerFruit | coverFruit | coverWine | coverOil | catchLeak
  deriving DecidableEq
open Action1012
def covered1012 : Action1012 → Bool
  | coverFruit | coverWine | coverOil => true
  | _ => false

theorem textualCase (a : Action1012) :
    ((words.drop 7).take 6 = ["וּמְכַסִּין", "אֶת", "הַפֵּירוֹת", "בַּכֵּלִים", "מִפְּנֵי", "הַדֶּלֶף."] ∧
     (words.drop 13).take 6 = ["וְכֵן", "כַּדֵּי", "יַיִן", "וְכֵן", "כַּדֵּי", "שֶׁמֶן."]) ∧
    (covered1012 a = true ↔ a = coverFruit ∨ a = coverWine ∨ a = coverOil) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Action1012) :
    ((words.drop 1).take 6 = ["מַשִּׁילִין", "פֵּירוֹת", "דֶּרֶךְ", "אֲרוּבָּה", "בְּיוֹם", "טוֹב."] ∧
     (words.drop 19).take 5 = ["וְנוֹתְנִין", "כְּלִי", "תַּחַת", "הַדֶּלֶף", "בַּשַּׁבָּת:"]) ∧
    (covered1012 a = false ↔ a = lowerFruit ∨ a = catchLeak) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CoveringGoodsAndCatchingTheLeak
