import VerifiedTalmud.Catalog
/-! 5:3:5. Assume the rise is observed. Overlay the earlier requirement to cover the trader’s work on the pair of cases here. Simply avoiding the calculation does not establish a gain. Assume one lot with no other costs. Distinguish permission in the reported case from a calculation of the exact half. Doubling the quoted amount fixes the required increase. -/
namespace Talmud.AFixedSumForHalfTheGain
open Catalog

def words : List String := ["הַנּוֹתֵן", "מָעוֹת", "לַחֲבֵירוֹ", "לִיקַּח", "בָּהֶן", "פֵּירוֹת", "לְמַחֲצִית", "שָׂכָר.", "אִם", "אָמַר.", "הֵא", "לָךְ", "מְנָה", "שֶׁאֵינוֹ", "יָכוֹל", "לַעֲמוֹד", "בִּפְרוֹטְרוּט.", "הֲרֵי", "זֶה", "אָסוּר.", "רָאָה", "פֵירוֹת", "מוֹקִירִין", "הֲרֵי", "זֶה", "מוּתָּר."]
def context5s3p1 : List String := ["משנה:", "אֵין", "מוֹשִׁיבִין", "חֶנְוָונִי", "לְמַחֲצִית", "שָׂכָר", "לֹא", "יִתֵּן", "לוֹ", "מָעוֹת", "לִיקַּח", "בָּהֶן", "פֵּירוֹת", "לְמַחֲצִית", "שָׂכָר", "אֶלָּא", "אִם", "כֵּן", "נוֹתֵן", "לוֹ", "שְׂכָרוֹ", "כְּפוֹעֵל", "בָּטֵל.", "אֵין", "מוֹשִׁיבִין", "תַּרְנוֹגַלִּין", "לְמֶחֱצָה", "וְאֵין", "שָׁמִין", "עֲגָלִים", "וּסְיָיחִים", "לְמֶחֱצָה", "אֶלָּא", "אִם", "כֵּן", "נוֹתֵן", "לוֹ", "שְׂכַר", "עֲמָלוֹ", "וּמְזוֹנוֹת.", "אֲבָל", "מְקַבְּלִין", "עֲגָלִים", "וּסְיָיחִים", "לְמֶחֱצָה", "וּמְגַדְּלִין", "אוֹתָן", "עַד", "שֶׁיְּהוּ", "שְׁלָשִּׁין", "וַחֲמוֹר", "עַד", "שֶׁתְּהֵא", "טוֹעֶנֶת."]


def supportedPayment (wages rise : Bool) := wages && rise
def gain (start finish : Nat) := finish - start

theorem basisForPayment (w : Bool) :
    ((context5s3p1.drop 15).take 8 = ["אֶלָּא", "אִם", "כֵּן", "נוֹתֵן", "לוֹ", "שְׂכָרוֹ", "כְּפוֹעֵל", "בָּטֵל."] ∧
     (words.drop 10).take 10 = ["הֵא", "לָךְ", "מְנָה", "שֶׁאֵינוֹ", "יָכוֹל", "לַעֲמוֹד", "בִּפְרוֹטְרוּט.", "הֲרֵי", "זֶה", "אָסוּר."] ∧
     (words.drop 20).take 6 = ["רָאָה", "פֵירוֹת", "מוֹקִירִין", "הֲרֵי", "זֶה", "מוּתָּר."]) ∧
    (supportedPayment w true ≠ supportedPayment w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem directionAndAmount (a b q : Nat) :
    ((words.drop 3).take 5 = ["לִיקַּח", "בָּהֶן", "פֵּירוֹת", "לְמַחֲצִית", "שָׂכָר."] ∧
     (words.drop 20).take 3 = ["רָאָה", "פֵירוֹת", "מוֹקִירִין"]) ∧
    (0 < q → (gain a b = 2*q ↔ b = a + 2*q)) := by
  refine ⟨by decide, ?_⟩
  unfold gain
  omega

end Talmud.AFixedSumForHalfTheGain
