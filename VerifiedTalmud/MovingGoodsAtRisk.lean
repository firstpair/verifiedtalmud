import VerifiedTalmud.Catalog
/-! 2:4:7. Model movement to safety as the stated exception. Keep the feared loss and protective purpose distinct, and exclude routine collection. Count equal units and suppose that each threatened unit left behind would spoil while each one moved is saved. This quantifies the reason for the exception without imposing a numerical minimum on the text. -/
namespace Talmud.MovingGoodsAtRisk
open Catalog

def words : List String := ["אֵין", "מְבִיאִין", "כֵּלִים", "מִבֵּית", "הָאוּמָּן.", "הָדָא", "אָמְרָה.", "פְּרַגְמַטֵיָא", "אָבֵדָה", "שָׁרִי", "מְטַלְטְלָתָא", "בַּמּוֹעֲדָא."]
def context2s4p1 : List String := ["משנה:", "אֵין", "לוֹקְחִין", "בָּתִּים", "עֲבָדִים", "וּבְהֵמָה", "וָאֲבָנִים", "אֶלָּא", "לְצוֹרֶךְ", "הַמּוֹעֵד", "אוֹ", "לְצוֹרֶךְ", "הַמּוֹכֵר", "שֶׁאֵין", "לוֹ", "מַה", "יֹּאכַל.", "אֵין", "מְפַנִּין", "מִבַּיִת", "לְבַיִת", "אֲבָל", "מְפַנֶּה", "הוּא", "לַחֲצֵרוֹ", "מִפְּנֵי", "שֶׁשִּׂמְחָה", "הִיא", "לוֹ.", "אֵין", "מְבִיאִין", "כֵּלִים", "מִבֵּית", "הָאוּמָּן", "אִם", "חוֹשֵׁשׁ", "לָהֶן", "מְפַנָּן", "לְחָצֵר", "אַחֶרֶת:"]


def transfer (risk toSafety : Bool) := risk && toSafety
def preserved (total threatened moved : Nat) :=
  total - (threatened - moved)

theorem limitedException (r : Bool) :
    ((context2s4p1.drop 34).take 6 = ["אִם", "חוֹשֵׁשׁ", "לָהֶן", "מְפַנָּן", "לְחָצֵר", "אַחֶרֶת:"] ∧
     (words.drop 0).take 5 = ["אֵין", "מְבִיאִין", "כֵּלִים", "מִבֵּית", "הָאוּמָּן."] ∧
     (words.drop 7).take 5 = ["פְּרַגְמַטֵיָא", "אָבֵדָה", "שָׁרִי", "מְטַלְטְלָתָא", "בַּמּוֹעֲדָא."]) ∧
    (transfer r true ≠ transfer r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem preventedLoss (m t n : Nat) :
    ((context2s4p1.drop 34).take 6 = ["אִם", "חוֹשֵׁשׁ", "לָהֶן", "מְפַנָּן", "לְחָצֵר", "אַחֶרֶת:"] ∧
     (words.drop 7).take 5 = ["פְּרַגְמַטֵיָא", "אָבֵדָה", "שָׁרִי", "מְטַלְטְלָתָא", "בַּמּוֹעֲדָא."]) ∧
    (m ≤ t → t ≤ n → preserved n t m = preserved n t 0 + m ∧ (preserved n t m = n ↔ m = t)) := by
  refine ⟨by decide, ?_⟩
  unfold preserved
  omega

end Talmud.MovingGoodsAtRisk
