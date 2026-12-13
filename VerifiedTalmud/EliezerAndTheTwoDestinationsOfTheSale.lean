import VerifiedTalmud.Catalog
/-! 4:4:3. The animals have different destinations. The prices go to a single fund. With the other assets fixed, two sets of prices produce equal receipts exactly when their combined proceeds match. Given the other assets and one sale price, receiving at least a target amount requires precisely the remaining shortfall from the second sale. Saturating subtraction includes a target already met. -/
namespace Talmud.EliezerAndTheTwoDestinationsOfTheSale
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "יֵשׁ", "בְּקָדְשֵׁי", "בֶדֶק", "הַבַּיִת", "שֶׁסְּתָם", "הֶקְדֵּישׁוֹת", "לְבֶדֶק", "הַבַּיִת.", "הֶקְדֵּשׁ", "בֶּדֶק", "הַבַּיִת", "חָל", "עַל", "הַכֹּל", "וּמוֹעֲלִין", "בְּגִידּוּלֵיהֶן", "וְאֵין", "בָּהֶן", "הֲנָיָיה", "לַכֹּהֲנִים.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "דְּרִבִּי", "לִיעֶזֶר", "הִיא.", "דְּתַנִּינָן.", "הַמַּקְדִּישׁ", "נְכָסָיו", "וְהָ‍יְתָה", "בָּהֶן", "בְּהֵמָה", "רְאוּיָה", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ", "זְכָרִים", "וּנְקֵיבוֹת.", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר.", "זְכָרִים", "יִימָּ‍כְרוּ", "לִצְרִיכֵי", "עוֹלוֹת", "וּנְקֵיבוֹת", "יִימָּ‍כְרוּ", "לִצְרִיכֵי", "זִבְחֵי", "שְׁלָמִים", "וּדְמֵיהֶן", "יִפְּלוּ", "עִם", "שְׁאָר", "נְכָסִים", "לְבֶדֶק", "הַבָּיִת.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "טַעֲמֵיהּ", "דְּרִבִּי", "לִעֶזֶר.", "וְאִישׁ", "כִּ‍י", "יַקְדִּשׁ", "אֶת", "בֵּיתוֹ", "קוֹדֶשׁ", "לַ‍יי.", "מַה", "אֲנָן", "קַיָימִין.", "אִם", "בְּבֵית", "דִּירָה.", "כְּבַר", "כָּתוּב", "אִם", "הַמַּקְדִּישׁ", "יִגְאַל", "אֶת", "בֵּיתָוֹ.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין.", "בְּמַקְדִּישׁ", "נְכָסָיו.", "מִיכָּן", "שֶׁסְּתָם", "הֶקְדֵּישׁוֹת", "לְבֶדֶק", "הַבַּיִת."]

def total (fund male female : Nat) := fund+male+female

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 40).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 60).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (f a b c d : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 2 = ["לִצְרִיכֵי", "עוֹלוֹת"] ∧
     (words.drop 49).take 3 = ["לִצְרִיכֵי", "זִבְחֵי", "שְׁלָמִים"] ∧
     (words.drop 52).take 7 = ["וּדְמֵיהֶן", "יִפְּלוּ", "עִם", "שְׁאָר", "נְכָסִים", "לְבֶדֶק", "הַבָּיִת."]) ∧
    (total f a b = total f c d ↔ a+b = c+d) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (goal f a b : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 7 = ["וּדְמֵיהֶן", "יִפְּלוּ", "עִם", "שְׁאָר", "נְכָסִים", "לְבֶדֶק", "הַבָּיִת."] ∧
     (words.drop 6).take 4 = ["שֶׁסְּתָם", "הֶקְדֵּישׁוֹת", "לְבֶדֶק", "הַבַּיִת."]) ∧
    (goal ≤ total f a b ↔ goal-(f+a) ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.EliezerAndTheTwoDestinationsOfTheSale
