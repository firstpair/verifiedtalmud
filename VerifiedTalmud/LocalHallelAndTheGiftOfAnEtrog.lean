import VerifiedTalmud.Catalog
/-! 3:10:1. Treat the two local practices as independent inputs. In this Sabbatical transaction record separate charges for the lulav and etrog. No market valuation is inferred. -/
namespace Talmud.LocalHallelAndTheGiftOfAnEtrog
open Catalog

def words : List String := ["משנה:", "מָקוֹם", "שֶׁנָּהֲגוּ", "לִכְפּוֹל", "יִכְפּוֹל", "לִפְשׁוֹט", "יִפְשׁוֹט", "לְבָרֵךְ", "אַחֲרָיו", "יְבָרֵךְ.", "הַכֹּל", "כְּמִנְהַג", "הַמְּדִינָה.", "הַלּוֹקֵחַ", "לוּלָב", "מֵחֲבֵרוֹ", "בַּשְּׁבִיעִית", "נוֹתֵן", "לוֹ", "אֶתְרוֹג", "בְּמַתָּנָה", "לְפִי", "שֶׁאֵין", "רַשַּׁאי", "לִיקְחוֹ", "בַּשְּׁבִיעִית:"]

abbrev practice1216 (repeatLines blessAfter : Bool) := (repeatLines,blessAfter)
abbrev transfer1216 (price : Nat) := (price,(0 : Nat))

theorem textualCase (r b : Bool) :
    ((words.drop 1).take 12 = ["מָקוֹם", "שֶׁנָּהֲגוּ", "לִכְפּוֹל", "יִכְפּוֹל", "לִפְשׁוֹט", "יִפְשׁוֹט", "לְבָרֵךְ", "אַחֲרָיו", "יְבָרֵךְ.", "הַכֹּל", "כְּמִנְהַג", "הַמְּדִינָה."]) ∧
    ((practice1216 r b).1 ≠ (practice1216 (!r) b).1 ∧ (practice1216 r b).2 = (practice1216 (!r) b).2) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

theorem consequence (p : Nat) :
    ((words.drop 13).take 13 = ["הַלּוֹקֵחַ", "לוּלָב", "מֵחֲבֵרוֹ", "בַּשְּׁבִיעִית", "נוֹתֵן", "לוֹ", "אֶתְרוֹג", "בְּמַתָּנָה", "לְפִי", "שֶׁאֵין", "רַשַּׁאי", "לִיקְחוֹ", "בַּשְּׁבִיעִית:"]) ∧
    ((transfer1216 p).1 + (transfer1216 p).2 = p ∧ (transfer1216 p).2 = 0) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.LocalHallelAndTheGiftOfAnEtrog
