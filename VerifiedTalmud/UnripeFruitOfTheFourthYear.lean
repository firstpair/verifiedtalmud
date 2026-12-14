import VerifiedTalmud.Catalog
/-! 1:5:4. The first flag says the produce is fruit; the second that it has ripened. Unripe grapes and figs may not be redeemed. The instruction is attributed to Rebbi Zavida, whose identity in the catalog is not settled. If redemption done against the rule is valid, burial is not needed. -/
namespace Talmud.UnripeFruitOfTheFourthYear
open Catalog

def words : List String := ["תַּנֵּי", "פֶּרִי", "אַתְּ", "פּוֹדֶה", "וְאֵין", "אַתְּ", "פּוֹדֶה", "לֹא", "בּוֹסֵר", "וְלֹא", "פַגִּים.", "הוֹרֵי", "רִבִּי", "זְבִידָא", "בְּאִילֵּין", "פָגֵּי", "תְּמָרָה", "שֶׁיִּקָּבֵרוּ.", "רִבִּי", "יוֹנָה", "בָּעֵי", "עָבַר", "וּפְדָיוֹ", "שֶׁמָּא", "אֵינוֹ", "פָדוּי.", "וְתֵימַר", "טָעוּן", "קְבוּרָה."]

abbrev redeemable (isFruit ripe : Bool) := isFruit && ripe
abbrev needsBurial (redeemedAnyway redemptionValid : Bool) := !(redeemedAnyway && redemptionValid)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 18).take 3 = ["רִבִּי", "יוֹנָה", "בָּעֵי"]) else
  false

theorem textualCase (f r : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 0).take 11 = ["תַּנֵּי", "פֶּרִי", "אַתְּ", "פּוֹדֶה", "וְאֵין", "אַתְּ", "פּוֹדֶה", "לֹא", "בּוֹסֵר", "וְלֹא", "פַגִּים."]) ∧
    (redeemable f false = false ∧ redeemable true r = r) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 21).take 5 = ["עָבַר", "וּפְדָיוֹ", "שֶׁמָּא", "אֵינוֹ", "פָדוּי."]) ∧
    (needsBurial true v = !v ∧ needsBurial false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.UnripeFruitOfTheFourthYear
