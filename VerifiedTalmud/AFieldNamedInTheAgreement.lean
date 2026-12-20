import VerifiedTalmud.Catalog
import VerifiedTalmud.OrchardLoss
/-! 9:2:1. Use Yitzḥak’s total-loss reading for the stated examples. Condition on positive rent and a positive proposed reduction, leaving the actual amount open. Focus on the designated property after complete loss of the specified feature. Model only a rent deduction with a zero floor. The text gives no amount. -/
namespace Talmud.AFieldNamedInTheAgreement
open Catalog

def words : List String := ["משנה:", "הַמְקַבֵּל", "שָׂדֶה", "מֵחֲבֵירוֹ", "וְהִיא", "בֵּית", "שְׁלָחִין", "אוֹ", "בֵית", "הָאִילָן.", "יָבַשׁ", "הַמַּעֲיָין", "וְנִקְצַץ", "הָאִילָן", "אֵינוֹ", "מְנַכֶּה", "לוֹ", "מֵחֲכִירוֹ.", "אִם", "אָמַר", "לוֹ", "הִשָּׂכֵר", "לִי", "שְׂדֵי", "בֵית", "שְׁלָחִין", "זוֹ", "אוֹ", "בֵית", "הָאִילָן", "זוֹ", "יָבַשׁ", "הַמַּעֲיָין", "וְנִקְצַץ", "הָאִילָן", "מְנַכֶּה", "לוֹ", "מֵחֲכִירוֹ."]
def context9s2p2 : List String := ["הלכה:", "הַמְקַבֵּל", "שָׂדֶה", "מֵחֲבֵירוֹ", "כול׳.", "אָמַר", "רִבִּי", "יִצְחָק.", "בְּשֶׁיָּבַשׁ", "כָּל", "הַמַּעֲיָין.", "בְּרַם", "אִין", "הֲוָה", "עֲמִיק", "תַּרְתֵּין", "קוֹמִין", "וְאַתְּ", "עֲבִיד", "ג̇", "קוֹמִין", "עֲמִיק", "יָכְלִין", "מֵימַר", "לֵיהּ.", "לַעֵי", "בֵיהּ", "וְהוּא", "סַגִּי."]
def context9s2p3 : List String := ["נִקְצַץ", "הָאִילָן.", "אָמַר", "רִבִּי", "יִצְחָק.", "בְּשֶׁנִּקְצַץ", "כָּל", "הָאִילָן.", "אֲבָל", "אִם", "נִשְׁתַּיֵיר", "בּוֹ", "מִמַּטַּע", "עֲשָׂרָה", "לְבֵית", "סְאָה", "יְכִיל", "מֵימַר", "לֵיהּ.", "בְּקַדְמִיתָא", "הֲווּ", "דְחָשִׁין", "וְלָא", "הֲווּ", "עָבְדִין", "סַגִין.", "בְּרַם", "כְּדוֹן", "הִינּוּן", "דְּלִילִין", "וְעָבְדִין", "סַגִין."]


open OrchardLoss
def rentDue (specific : Bool) (remaining rent reduction : Nat) :=
  if specific && decide (remaining = 0) then rent - reduction else rent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((context9s2p2.drop 5).take 3 = ["אָמַר", "רִבִּי", "יִצְחָק."]) else
  false

theorem namedField (s : Bool) (n r d : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (context9s2p2.drop 8).take 3 = ["בְּשֶׁיָּבַשׁ", "כָּל", "הַמַּעֲיָין."] ∧
     (context9s2p3.drop 5).take 3 = ["בְּשֶׁנִּקְצַץ", "כָּל", "הָאִילָן."] ∧
     (words.drop 10).take 8 = ["יָבַשׁ", "הַמַּעֲיָין", "וְנִקְצַץ", "הָאִילָן", "אֵינוֹ", "מְנַכֶּה", "לוֹ", "מֵחֲכִירוֹ."] ∧
     (words.drop 18).take 13 = ["אִם", "אָמַר", "לוֹ", "הִשָּׂכֵר", "לִי", "שְׂדֵי", "בֵית", "שְׁלָחִין", "זוֹ", "אוֹ", "בֵית", "הָאִילָן", "זוֹ"]) ∧
    (0 < r → 0 < d → (rentDue s n r d ≠ rentDue false n r d ↔ deduct «rabbi-yitzhak» (s = true) n)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> by_cases h : n = 0 <;> simp [rentDue, deduct, h] <;> omega

theorem maximumDeduction (r d : Nat) :
    ((words.drop 15).take 3 = ["מְנַכֶּה", "לוֹ", "מֵחֲכִירוֹ."]) ∧
    (rentDue true 0 r d = 0 ↔ r ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [rentDue] <;> omega

end Talmud.AFieldNamedInTheAgreement
