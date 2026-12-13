import VerifiedTalmud.Catalog
/-! 1:5:5. In Rabbi Levi’s report from Rabbi Shimon ben Lakish the contribution precedes Haman’s payment. Given integer dates, an earlier collection by k periods succeeds exactly when k exceeds the original delay and the target date is positive. Once the gift comes first, postponing it preserves that priority exactly for postponements shorter than the gap. -/
namespace Talmud.LeviShekelsBeforeHaman
open Catalog

def words : List String := ["רִבִּי", "לֵוִי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "צָפָה", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "שֶׁהָמָן", "הָרָשָׁע", "עָתִיד", "לִשְׁקוֹל", "כַּסְפּוֹ", "עַל", "יִשְׂרָאֵל.", "אָמַר.", "מוּטָּב", "שֶׁיַּקְדִּים", "כַּסְפָּן", "שֶׁלְבָּנַיי", "לְכַסְפּוֹ", "שֵׁלְאוֹתוֹ", "הָרָשָׁע.", "לְפִיכָךְ", "מַקדִּימִין", "וְקוֹרִין", "בְּפָרָשַׁת", "שְׁקָלִים."]

def precedes (gift payment : Nat) := gift < payment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 0).take 2 = ["רִבִּי", "לֵוִי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «haman» then decide ((words.drop 11).take 1 = ["שֶׁהָמָן"]) else
  false

theorem textualCase (collect k pay : Nat) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «haman» = true ∧
     (words.drop 19).take 7 = ["מוּטָּב", "שֶׁיַּקְדִּים", "כַּסְפָּן", "שֶׁלְבָּנַיי", "לְכַסְפּוֹ", "שֵׁלְאוֹתוֹ", "הָרָשָׁע."] ∧
     (words.drop 26).take 5 = ["לְפִיכָךְ", "מַקדִּימִין", "וְקוֹרִין", "בְּפָרָשַׁת", "שְׁקָלִים."]) ∧
    ((pay ≤ collect) → (precedes (collect-k) pay ↔ 0 < pay ∧ collect-pay < k)) := by
  refine ⟨by decide, ?_⟩
  unfold precedes
  omega

theorem consequence (g p d : Nat) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «haman» = true ∧
     (words.drop 11).take 7 = ["שֶׁהָמָן", "הָרָשָׁע", "עָתִיד", "לִשְׁקוֹל", "כַּסְפּוֹ", "עַל", "יִשְׂרָאֵל."] ∧
     (words.drop 19).take 7 = ["מוּטָּב", "שֶׁיַּקְדִּים", "כַּסְפָּן", "שֶׁלְבָּנַיי", "לְכַסְפּוֹ", "שֵׁלְאוֹתוֹ", "הָרָשָׁע."]) ∧
    (precedes g p → (precedes (g+d) p ↔ d < p-g)) := by
  refine ⟨by decide, ?_⟩
  unfold precedes
  omega

end Talmud.LeviShekelsBeforeHaman
