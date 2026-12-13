import VerifiedTalmud.Catalog
/-! 6:1:9. Treat designation and delivery as the two possible activating events in the dispute over repayment. The two timing rules differ precisely after designation without delivery. The status of the repayment before either event and after both events is identical on both accounts. Adding the intervening observation makes it possible to recover the rule. -/
namespace Talmud.ElazarAndTheStageOfSeparation
open Catalog

def words : List String := ["אִם", "רָצָה", "כֹּהֵן", "לִמְחוֹל", "אֵינוֹ", "מוֹחֵל.", "בִּשֶׁלֹּא", "הִפְרִישׁ.", "הִפְרִישׁ", "וְאַחַר", "כָּךְ", "אָכַל", "פְּלוּגְתָא", "דְּרִבִּי", "וּדְרִבִּי", "לָעְזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן.", "דְּתַנֵּי", "וְנָתַן", "לַכֹּהֵן", "אֶת", "הַקּוֹדֶשׁ", "מַתָּנָתוֹ", "מְקַדְּשָׁתוֹ", "מִלּוֹכַל", "בִּתְרוּמָה.", "וְאַף", "הַפְרָשָׁתוֹ", "מְקַדְּשָׁתוֹ", "לְחַיֵיב", "עָלָיו", "חוֹמֶשׁ", "דִּבְרֵי", "רִבִּי", "לָעְזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן.", "וְאַף", "הַפְרָשָׁתוֹ", "מְקַדְּשָׁתוֹ", "לְחַיֵיב", "עָלָיו", "קֶרֶן", "וְחוֹמֶשׁ", "מִלּוֹכַל", "בִּתְרוּמָה."]

def effective (early separated delivered : Bool) := delivered || (early && separated)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 13).take 1 = ["דְּרִבִּי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 35).take 5 = ["רִבִּי", "לָעְזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן."]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 24).take 2 = ["מַתָּנָתוֹ", "מְקַדְּשָׁתוֹ"] ∧
     (words.drop 28).take 3 = ["וְאַף", "הַפְרָשָׁתוֹ", "מְקַדְּשָׁתוֹ"] ∧
     (words.drop 31).take 3 = ["לְחַיֵיב", "עָלָיו", "חוֹמֶשׁ"]) ∧
    (effective true s d ≠ effective false s d ↔ s = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 6).take 2 = ["בִּשֶׁלֹּא", "הִפְרִישׁ."] ∧
     (words.drop 8).take 4 = ["הִפְרִישׁ", "וְאַחַר", "כָּךְ", "אָכַל"] ∧
     (words.drop 24).take 2 = ["מַתָּנָתוֹ", "מְקַדְּשָׁתוֹ"]) ∧
    ((effective a false false,effective a true true) = (effective b false false,effective b true true) ∧ (effective a true false = effective b true false ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ElazarAndTheStageOfSeparation
