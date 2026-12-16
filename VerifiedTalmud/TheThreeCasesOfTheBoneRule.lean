import VerifiedTalmud.Catalog
/-! 7:11:1. Record the historical classification only. The comparison distinguishes the act and the purity status of the offering. Leaving a remainder and breaking a bone of an impure offering yield the same negative finding. It does not establish general permission. -/
namespace Talmud.TheThreeCasesOfTheBoneRule
open Catalog

def words : List String := ["משנה:", "כָּל", "הַנֶּאֱכָל", "בְּשׁוֹר", "הַגָּדוֹל", "יֵאָכֵל", "בִּגְדִי", "הָרַךְ", "וְרָאשֵׁי", "כְנָפַיִם", "וְהַסְּחוּסִין.", "הַשּׁוֹבֵר", "אֶת", "הָעֶצֶם", "בְּפֶסַח", "טָהוֹר", "הֲרֵי", "זֶה", "לוֹקֶה", "אַרְבָּעִים", "אֲבָל", "הַמּוֹתִיר", "בַּטָּהוֹר", "וְהַשּׁוֹבֵר", "בַּטָּמֵא", "אֵינוֹ", "לוֹקֶה", "אֶת", "הָאַרְבָּעִים:"]

inductive Case1159 where
  | pureBreak | pureLeft | impureBreak
  deriving DecidableEq
open Case1159
def sanction1159 : Case1159 → Bool
  | pureBreak => true
  | _ => false

theorem textualCase (c : Case1159) :
    ((words.drop 11).take 18 = ["הַשּׁוֹבֵר", "אֶת", "הָעֶצֶם", "בְּפֶסַח", "טָהוֹר", "הֲרֵי", "זֶה", "לוֹקֶה", "אַרְבָּעִים", "אֲבָל", "הַמּוֹתִיר", "בַּטָּהוֹר", "וְהַשּׁוֹבֵר", "בַּטָּמֵא", "אֵינוֹ", "לוֹקֶה", "אֶת", "הָאַרְבָּעִים:"]) ∧
    (sanction1159 c = true ↔ c = pureBreak) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 20).take 9 = ["אֲבָל", "הַמּוֹתִיר", "בַּטָּהוֹר", "וְהַשּׁוֹבֵר", "בַּטָּמֵא", "אֵינוֹ", "לוֹקֶה", "אֶת", "הָאַרְבָּעִים:"]) ∧
    (pureLeft ≠ impureBreak ∧ sanction1159 pureLeft = sanction1159 impureBreak) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeCasesOfTheBoneRule
