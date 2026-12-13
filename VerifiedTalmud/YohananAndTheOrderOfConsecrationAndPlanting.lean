import VerifiedTalmud.Catalog
/-! 1:3:8. In the comparison attributed to Yohanan, planting first incurs the stated obligation. Reversing times changes the result precisely for distinct times. The model assigns no legal conclusion to a tie. Keep planting fixed and exclude simultaneous events. Only a delay across the planting time changes the classification. This argument concerns the cited comparison and leaves the proposed analogy with an old tree open. -/
namespace Talmud.YohananAndTheOrderOfConsecrationAndPlanting
open Catalog

def words : List String := ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "שָׁרָשִׁים", "אֵין", "בָּהֶן", "מַמָּשׁ.", "אָמַר", "רִבִּי", "זְעִירָא", "לְרִבִּי", "יוֹסֵי", "בְּפֵירוּשׁ", "שְׁמַעְתָּנָהּ", "מִן", "רִבִּי", "יוֹחָנָן", "אוֹ", "מִן", "שִׁיטָּתֵיהּ", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "וְתַנֵּי", "כֵן", "הִקְדִּישׁ", "וְאַחַר", "כָּךְ", "נָטַע", "פָּטוּר", "מִן", "הֶעָרְלָה.", "נָטַע", "וְאַחַר", "כָּךְ", "הִקְדִּישׁ", "חַיָיב", "בְּעָרְלָה.", "וְאַתּוּן", "סָבְרִין", "מֵימַר", "הֶקְדֵּשׁ", "פָּטוּר", "וּזְקֵנָה", "פָּטוּר.", "וְלָא", "דָמְיָא", "הֶקְדֵּשׁ", "רָאוּי", "הוּא", "לִפְדּוֹתוֹ", "וּלְחַיְיבוֹ", "הוֹאִיל", "וְרָאוּי", "לַחֲשׁוֹב", "וּלְחַיְיבוֹ", "אִית", "לָךְ", "גַּבֵּי", "זְקֵינָה", "רָאוּי", "לַחֲשׁוֹב", "עָלֶיהָ", "וּלְחַיְיבָהּ."]

def caseOrder (consecrated planted : Nat) := planted < consecrated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (c p : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 7 = ["הִקְדִּישׁ", "וְאַחַר", "כָּךְ", "נָטַע", "פָּטוּר", "מִן", "הֶעָרְלָה."] ∧
     (words.drop 34).take 6 = ["נָטַע", "וְאַחַר", "כָּךְ", "הִקְדִּישׁ", "חַיָיב", "בְּעָרְלָה."]) ∧
    (¬ (caseOrder c p ↔ caseOrder p c) ↔ c ≠ p) := by
  refine ⟨by decide, ?_⟩
  unfold caseOrder
  omega

theorem consequence (c p d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 6 = ["נָטַע", "וְאַחַר", "כָּךְ", "הִקְדִּישׁ", "חַיָיב", "בְּעָרְלָה."] ∧
     (words.drop 49).take 4 = ["הֶקְדֵּשׁ", "רָאוּי", "הוּא", "לִפְדּוֹתוֹ"]) ∧
    (c ≠ p → c + d ≠ p → (¬ (caseOrder c p ↔ caseOrder (c+d) p) ↔ c < p ∧ p < c+d)) := by
  refine ⟨by decide, ?_⟩
  unfold caseOrder
  omega

end Talmud.YohananAndTheOrderOfConsecrationAndPlanting
