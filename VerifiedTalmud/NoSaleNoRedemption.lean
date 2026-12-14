import VerifiedTalmud.Catalog
/-! 1:1:12. The flags record a sale and a redemption. The status holds only when neither occurs. The analogy reported in Rabbi Yoḥanan’s name applies the same double exclusion here. Exchanging the two flags leaves the result unchanged. -/
namespace Talmud.NoSaleNoRedemption
open Catalog

def words : List String := ["רִבִּי", "אַבָּא", "בַּר", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "נֶאֱמַר", "כָּאן", "לֹא", "יִגָּאֵל.", "וְנֶאֱמַר", "בְּחֶרְמֵי", "כֹהֲנִים", "לֹא", "יִמָּכֵר", "וְלֹא", "יִגָּאֵל.", "מַה", "לֹא", "יִגָּאֵל", "הָאָמוּר", "בְּחֶרְמֵי", "כֹהֲנִים", "אֵינוֹ", "לֹא", "נִמְכַּר", "וְלֹא", "נִגְאַל.", "אַף", "לֹא", "יִגָּאֵל", "הָאָמוּר", "כָּאן", "אֵינוֹ", "לֹא", "נִמְכַּר", "וְלֹא", "נִגְאַל.", "רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָיה", "בָּעֵא", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "כְּלוּם", "כְּתִיב", "בִּבְכוֹר", "לֹא", "תִפָּדֶה", "בְּבַעַל", "מוּם.", "מַעֲשֵׂר", "בְּהֵמָה", "לֹא", "חִלְּקָה", "הַתּוֹרָה", "בֵּין", "חַי", "בֵּין", "שָׁחוּט", "בֵּין", "תָּמִים", "בֵּין", "בַּעַל", "מוּם."]

abbrev retained (sold redeemed : Bool) := !sold && !redeemed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-b-yaakov» then decide ((words.drop 0).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "יַעֲקֹב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["בְּשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-abba-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 5 = ["אֵינוֹ", "לֹא", "נִמְכַּר", "וְלֹא", "נִגְאַל."]) ∧
    (retained s r = true ↔ s = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-abba-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 10 = ["אַף", "לֹא", "יִגָּאֵל", "הָאָמוּר", "כָּאן", "אֵינוֹ", "לֹא", "נִמְכַּר", "וְלֹא", "נִגְאַל."]) ∧
    (retained s r = retained r s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.NoSaleNoRedemption
