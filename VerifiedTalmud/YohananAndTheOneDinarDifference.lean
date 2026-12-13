import VerifiedTalmud.Catalog
/-! 8:4:2. In Rabbi Yoḥanan’s explanation of the valuation, a sown value of one dinar yields the stated one-dinar reserve exactly at an unsown value of two. The difference method in the discussion of Rabbi Meir is invariant under adding the same amount to each appraisal. -/
namespace Talmud.YohananAndTheOneDinarDifference
open Catalog

def words : List String := ["הלכה:", "נָפְלוּ", "לָהּ", "כְּסָפִים", "יִלָּקַח", "בָּהֶן", "קַרְקַע", "כול׳.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "דְרִבִּי", "מֵאִיר", "הִיא.", "דְּרִבִּי", "מֵאִיר", "עֲבַד", "מְחוּבָּרִין", "כִּתְלוּשִׁין.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְלֹא", "שְׁמִיעַ", "דָּמַר", "רִבִּי", "יוֹסֶי", "בֶּן", "חְנִינָה.", "לֹא", "אָמַר", "רִבִּי", "מֵאִיר", "אֶלָּא", "בְקָמָה", "הָעוֹמֶדֶת", "לְהִיקָּצֵר", "וּגְפָנִים", "עוֹמְדוֹת", "להִיבָּצֵר.", "הָא", "שַׁחַת", "לֹא.", "בְּרַם", "הָכָא", "אֲפִילוּ", "שַׁחַת.", "רִבִּי", "יִרְמְיָה", "בְעָא.", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "מֵאִיר.", "תַּמָּן", "לָא", "עֲבַד", "מְחוּבָּרִין", "כִּתְלוּשִׁין", "וְהָכָא", "עֲבַד", "מְחוּבָּרִין", "כִּתְלוּשִׁין.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "לֹא", "דְּרִבִּי", "מֵאִיר", "עֲבַד", "מְחוּבָּרִין", "כִּתְלוּשִׁין.", "אֵלָּא", "אִם", "אַתָּה", "רוֹאֶה", "קָמָה", "קְצוּרָה", "אַתְּ", "מְיַיפֶּה", "כּוֹחָהּ", "שֶׁל", "אִשָּׁה.", "שָׂדֶה", "שֶׁלֹּא", "נִזְרְעָה", "אַתְּ", "מְיַיפֶּה", "כּוֹחוֹ", "שֶׁלָּאִישׁ.", "מִסָּפֵק", "שָׁמִין", "אוֹתָהּ", "כָּמָּה", "הָיְתָה", "יָפָה", "עַד", "שֶׁלֹּא", "נִזְרְעָה", "וְכַמָּה", "הִיא", "יָפָה", "מִשֶּׁנִּזְרְעָה.", "עַד", "שֶׁלֹּא", "נִזְרְעָה", "הִיא", "טָבָה", "תְּרֵין", "דֵּינָרִין.", "מִשֶּׁנִּזְרְעָה", "הִיא", "יָפָה", "חַד", "דֵּינָר.", "אוֹתוֹ", "הַדֵּינָר", "יִלָּקַח", "בּוֹ", "קַרְקַע", "וְהוּא", "אוֹכֵל", "פֵּירוֹת."]

def reserve (unsown sown : Nat) := unsown - sown

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 64).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-meir» then decide ((words.drop 52).take 2 = ["דְּרִבִּי", "מֵאִיר."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 103).take 12 = ["עַד", "שֶׁלֹּא", "נִזְרְעָה", "הִיא", "טָבָה", "תְּרֵין", "דֵּינָרִין.", "מִשֶּׁנִּזְרְעָה", "הִיא", "יָפָה", "חַד", "דֵּינָר."] ∧
     (words.drop 115).take 5 = ["אוֹתוֹ", "הַדֵּינָר", "יִלָּקַח", "בּוֹ", "קַרְקַע"]) ∧
    (reserve n 1 = 1 ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold reserve
  omega

theorem consequence (u s k : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 91).take 12 = ["שָׁמִין", "אוֹתָהּ", "כָּמָּה", "הָיְתָה", "יָפָה", "עַד", "שֶׁלֹּא", "נִזְרְעָה", "וְכַמָּה", "הִיא", "יָפָה", "מִשֶּׁנִּזְרְעָה."]) ∧
    (reserve (u+k) (s+k) = reserve u s) := by
  refine ⟨by decide, ?_⟩
  unfold reserve
  omega

end Talmud.YohananAndTheOneDinarDifference
