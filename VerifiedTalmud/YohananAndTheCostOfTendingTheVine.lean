import VerifiedTalmud.Catalog
/-! 1:1:10. Model the qualification at the end of the report by comparing the value of the crop with the cost of tending it. The woodland exception changes the result relative to settled land only for a crop below that cost. For a woodland vine, any increase at least equal to the remaining cost makes the qualification apply. When yield already covers cost the required increase is zero. -/
namespace Talmud.YohananAndTheCostOfTendingTheVine
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק", "גֶּפֶן", "שֶׁעָלַת", "בְּמָקוֹם", "חוֹרְשִׁין", "פְּטוּרָה", "מִן", "הֶעָרְלָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "אֲפִילוּ", "נְטָעָהּ.", "וְהָתַנִּינָן", "הָעוֹלֶה", "מֵאֵילָיו", "חַיָיב", "בְּעוֹרְלָה.", "תַּמָּן", "בְּשֶׁנְּטָעָן", "בְּמָקוֹם", "יִישׁוּב.", "בְּרַם", "הָכָא", "שֶׁנְּטָעָהּ", "בְּמָקוֹם", "חוֹרְשִׁין.", "אָמַר", "רִבִּי", "לָיעְזָר", "הָדָא", "דְתֵימַר", "בְּשֶׁאֵינָהּ", "עוֹשָׂה", "כְדֵי", "טְפֵילָתָהּ.", "אֲבָל", "אִם", "הָיְתָה", "עוֹשָׂה", "כְדֵי", "טְפֵילָתָהּ", "חַיֶיבֶת."]

def owes (woodland : Bool) (yieldValue cost : Nat) := woodland = false ∨ cost ≤ yieldValue

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 3).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק"]) else
  false

theorem textualCase (y c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 24).take 4 = ["תַּמָּן", "בְּשֶׁנְּטָעָן", "בְּמָקוֹם", "יִישׁוּב."] ∧
     (words.drop 28).take 5 = ["בְּרַם", "הָכָא", "שֶׁנְּטָעָהּ", "בְּמָקוֹם", "חוֹרְשִׁין."] ∧
     (words.drop 43).take 6 = ["אִם", "הָיְתָה", "עוֹשָׂה", "כְדֵי", "טְפֵילָתָהּ", "חַיֶיבֶת."]) ∧
    (¬ (owes true y c ↔ owes false y c) ↔ y < c) := by
  refine ⟨by decide, ?_⟩
  simp [owes]

theorem consequence (y c k : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 7).take 7 = ["גֶּפֶן", "שֶׁעָלַת", "בְּמָקוֹם", "חוֹרְשִׁין", "פְּטוּרָה", "מִן", "הֶעָרְלָה."] ∧
     (words.drop 38).take 4 = ["בְּשֶׁאֵינָהּ", "עוֹשָׂה", "כְדֵי", "טְפֵילָתָהּ."]) ∧
    (owes true (y+k) c ↔ c-y ≤ k) := by
  refine ⟨by decide, ?_⟩
  simp [owes]; omega

end Talmud.YohananAndTheCostOfTendingTheVine
