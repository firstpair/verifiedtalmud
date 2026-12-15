import VerifiedTalmud.Catalog
/-! 1:6:6. Take one mina as one hundred in the given units. The greater of the stated and current prices reproduces both examples. Generalize the two examples by taking the greater amount. The result describes the model for the pending Temple purchase. -/
namespace Talmud.TheTempleCowAndTwoPriceMovements
open Catalog

def words : List String := ["אֲמִירָתִי", "לְגָבוֹהַּ", "כִּמְסִירָתִי", "לַהֶדְיוֹט.", "כֵּיצַד.", "לָקַח", "פָּרָה", "מִן", "הַהֶקְדֵּשׁ", "בְּמָאתַיִם.", "לֹא", "הִסְפִּיק", "לְהָבִיא", "מָאתַיִם", "עַד", "שֶׁעָמַד", "בִּמְנָה.", "מֵבִיא", "מָאתַיִם.", "הָדָא", "הִיא", "אֲמִירָתִי", "לְגָבוֹהַּ", "כִּמְסִירָתִי", "לַהֶדְיוֹט.", "פָּרָה", "מִן", "הַהֶקְדֵּשׁ", "בִּמְנָה.", "לֹא", "הִסְפִּיק", "לְהָבִיא", "מְנָה", "עַד", "שֶׁעָמַד", "בְּמָאתַיִם.", "מֵבִיא", "מָאתַיִם.", "הָדָא", "הִיא", "דִכְתִיב", "וְיָסַף", "חֲמִישִּׁית", "כֶּסֶף", "עֶרְכְּךָ", "עָלָיו", "וְקָם", "לוֹ.", "הָא", "אִם", "יוֹסִיף", "הֲרֵי", "הוּא", "קָם", "לוֹ", "וְאִם", "לָאו", "אֵינוֹ", "קָם", "לוֹ.", "שׁוֹר", "זֶה", "עוֹלָה", "וּבַיִת", "זֶה", "קָרְבָּן.", "קָנָה", "הֶקְדֵּשׁ", "בְּכָל", "מָקוֹם", "שֶׁהוּא.", "דִּכְתִיב", "לַיי", "הָאָרֶץ", "וּמְלוֹאָהּ", "וגו׳.", "וּבְהֶדְיוֹט", "לֹא", "קָנָה", "עַד", "שָׁעָה", "שֶׁיַּחֲזִיק."]

abbrev due71 (promised current : Nat) := max promised current

theorem textualCase  :
    ((words.drop 5).take 5 = ["לָקַח", "פָּרָה", "מִן", "הַהֶקְדֵּשׁ", "בְּמָאתַיִם."] ∧
     (words.drop 14).take 5 = ["עַד", "שֶׁעָמַד", "בִּמְנָה.", "מֵבִיא", "מָאתַיִם."] ∧
     (words.drop 25).take 4 = ["פָּרָה", "מִן", "הַהֶקְדֵּשׁ", "בִּמְנָה."] ∧
     (words.drop 33).take 5 = ["עַד", "שֶׁעָמַד", "בְּמָאתַיִם.", "מֵבִיא", "מָאתַיִם."]) ∧
    (due71 200 100 = 200 ∧ due71 100 200 = 200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p c : Nat) :
    ((words.drop 0).take 4 = ["אֲמִירָתִי", "לְגָבוֹהַּ", "כִּמְסִירָתִי", "לַהֶדְיוֹט."] ∧
     (words.drop 48).take 12 = ["הָא", "אִם", "יוֹסִיף", "הֲרֵי", "הוּא", "קָם", "לוֹ", "וְאִם", "לָאו", "אֵינוֹ", "קָם", "לוֹ."]) ∧
    (due71 p c = p ↔ c ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold due71
  omega

end Talmud.TheTempleCowAndTwoPriceMovements
