import VerifiedTalmud.Catalog
/-! 3:1:3. Taking Rabbi Yose’s distinction between interior and exterior, a supplement reaches a given target exactly when it covers the deficit computed from the exterior alone. Rabbi Benjamin bar Levi locates the dispute in inspection. If the outside is insufficient but the whole would reach the target, counting the interior would hide a positive deficit. -/
namespace Talmud.BenjaminCucumberInspection
open Catalog

def words : List String := ["תַּנֵּי", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "אֵין", "לָךְ", "מַר", "בְּקִישׁוּת", "אֶלָּא", "תוֹכוֹ.", "כֵּיצַד", "הוּא", "עוֹשֶׂה", "מוֹסִיף", "עַל", "הַחִיצוֹן", "שֶׁלָּהּ", "וְתוֹרֵם.", "רִבִּי", "בִּנְיָמִן", "בַּר", "לֵוִי", "בָּעֵי", "דָּבָר", "שֶׁאֶיפְשַׁר", "לָךְ", "לַעֲמוֹד", "עָלָיו", "חֲכָמִים", "חֲלוּקִין", "עָלָיו", "אֶלָּא", "עַל", "עִיקַּר", "בְּדִיקָתָהּ", "חֲלוּקִין."]

def shortfall (outer target : Nat) := target - outer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rebbi-benjamin-b-levi» then decide ((words.drop 18).take 4 = ["רִבִּי", "בִּנְיָמִן", "בַּר", "לֵוִי"]) else
  false

theorem textualCase (outer goal extra : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rebbi-benjamin-b-levi» = true ∧
     (words.drop 4).take 14 = ["אֵין", "לָךְ", "מַר", "בְּקִישׁוּת", "אֶלָּא", "תוֹכוֹ.", "כֵּיצַד", "הוּא", "עוֹשֶׂה", "מוֹסִיף", "עַל", "הַחִיצוֹן", "שֶׁלָּהּ", "וְתוֹרֵם."]) ∧
    (goal ≤ outer + extra ↔ shortfall outer goal ≤ extra) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

theorem consequence (t outer inner : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rebbi-benjamin-b-levi» = true ∧
     (words.drop 13).take 5 = ["מוֹסִיף", "עַל", "הַחִיצוֹן", "שֶׁלָּהּ", "וְתוֹרֵם."] ∧
     (words.drop 31).take 5 = ["אֶלָּא", "עַל", "עִיקַּר", "בְּדִיקָתָהּ", "חֲלוּקִין."]) ∧
    (outer < t → t ≤ outer + inner → shortfall (outer+inner) t = 0 ∧ 0 < shortfall outer t) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

end Talmud.BenjaminCucumberInspection
