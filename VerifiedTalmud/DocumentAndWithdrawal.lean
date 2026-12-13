import VerifiedTalmud.Catalog
/-! 1:2:4. Rabbi Abbahu distinguishes a monetary document from a gift. A risk of withdrawal common to both cannot single out the gift. The reply shifts to the master’s possible withdrawal during famine. To distinguish the documents on this ground, the gift must carry a risk absent on the monetary side. -/
namespace Talmud.DocumentAndWithdrawal
open Catalog

def words : List String := ["בִּשְׁטָר.", "רִבִּי", "אַבָּהוּ", "אָמַר.", "בִּשְׁטָר", "שֶׁלְּכֶסֶף.", "הָא", "בִשְׁטָר", "שֶׁל", "מַתָּנָה", "לֹא.", "שֶׁמָּא", "יַחֲזוֹר", "בּוֹ", "הָעֶבֶד.", "מֵעַתָּה", "אֲפִילוּ", "בִּשְׁטָר", "שֶׁלְּכֶסֶף", "יָכוֹל", "הוּא", "לַחֲזוֹר", "בּוֹ.", "אָמַר", "לוֹ.", "שֶׁמָּא", "תָבוֹא", "שְׁנַת", "רְעָבוֹן", "וְיַחֲזוֹר", "בּוֹ", "רַבּוֹ."]

def supportsDistinction (giftRisk paymentRisk : Bool) := giftRisk && !paymentRisk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 4).take 7 = ["בִּשְׁטָר", "שֶׁלְּכֶסֶף.", "הָא", "בִשְׁטָר", "שֶׁל", "מַתָּנָה", "לֹא."] ∧
     (words.drop 16).take 7 = ["אֲפִילוּ", "בִּשְׁטָר", "שֶׁלְּכֶסֶף", "יָכוֹל", "הוּא", "לַחֲזוֹר", "בּוֹ."]) ∧
    (supportsDistinction r r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 25).take 7 = ["שֶׁמָּא", "תָבוֹא", "שְׁנַת", "רְעָבוֹן", "וְיַחֲזוֹר", "בּוֹ", "רַבּוֹ."]) ∧
    (supportsDistinction g m = true ↔ g = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

end Talmud.DocumentAndWithdrawal
