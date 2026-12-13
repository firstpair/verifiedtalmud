import VerifiedTalmud.Catalog
/-! 5:1:6. Start with an undertaking allowing either pan. Compare leaving that choice open with treating the first later specification as binding. A difference occurs exactly when the pan ultimately used differs from the first specification. In an exclusive choice between the two pans, exchanging both labels preserves the verdict. Exchanging only the pan supplied changes it precisely if the undertaking is fixed. -/
namespace Talmud.YirmeyahAndTheChoiceOfPan
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "הָאוֹמֵר.", "הֲרֵי", "עָלַי", "בַּמַּחֲבַת.", "וְהֵבִיא", "בַמַּרְחֶשֶׁת.", "בַּמַּרְחֶשֶׁת.", "וְהֵבִיא", "בַּמַּחֲבַת.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "דְּבֵית", "שַׁמַּי", "הִיא.", "דְּבֵית", "שַׁמַּי", "אוֹמְרִים.", "הֶקְדֵּשׁ", "טָעוּת", "הֶקְדֵּשׁ.", "רִבִּי", "זְעִירָה", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "וְלָמָּה", "לֵי", "נָן", "פָּ‍תְרִין", "לָהּ", "דִּבְרֵי", "הַכֹּל", "בְּאוֹמֵר", "בַּמַּחֲבַת", "אָמַרְתִּי.", "אֲבָל", "אִם", "אָמַר.", "הֲרֵי", "עָלַי", "בַּמַּחֲבַת.", "וְחָזַר", "וְאָמַר.", "בַּמַּרְחֶשֶׁת.", "יָצָא.", "אָתָא", "רִבִּי", "חֲנִינָא", "וְרִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "רִבִּי", "יִרְמְיָה", "בָעֵי.", "אָמַר.", "הֲרֵי", "עָלַי", "אוֹ", "בַמַּחֲבַת", "אוֹ", "בַמַּרְחֶשֶׁת.", "וְחָזַר", "וְאָמַר.", "בַּמַּחֲבַת.", "וְחָזַר", "וְאָמַר.", "בַּמַּרְחֶשֶׁת.", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "אָחָא", "רִבִּי", "חָמָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי.", "קוֹבְעָן", "אֲפִילוּ", "בְפֶה.", "סָ‍בְרִין", "מֵימַר.", "אֲפִילוּ", "יָמִים", "טוֹבִים", "קוֹבְעִין.", "אֲפִילוּ", "כֵלִים", "קוֹבְעִין."]

def fulfills (locked first delivered : Bool) := !locked || first == delivered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 64).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 68).take 6 = ["הֲרֵי", "עָלַי", "אוֹ", "בַמַּחֲבַת", "אוֹ", "בַמַּרְחֶשֶׁת."] ∧
     (words.drop 74).take 3 = ["וְחָזַר", "וְאָמַר.", "בַּמַּחֲבַת."] ∧
     (words.drop 49).take 3 = ["וְחָזַר", "וְאָמַר.", "בַּמַּרְחֶשֶׁת."] ∧
     (words.drop 92).take 3 = ["קוֹבְעָן", "אֲפִילוּ", "בְפֶה."]) ∧
    (fulfills true a b ≠ fulfills false a b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (f x y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 5 = ["הֲרֵי", "עָלַי", "בַּמַּחֲבַת.", "וְהֵבִיא", "בַמַּרְחֶשֶׁת."] ∧
     (words.drop 8).take 3 = ["בַּמַּרְחֶשֶׁת.", "וְהֵבִיא", "בַּמַּחֲבַת."]) ∧
    (fulfills f x y = fulfills f (!x) (!y) ∧ (fulfills f x y ≠ fulfills f x (!y) ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases x <;> cases y <;> decide

end Talmud.YirmeyahAndTheChoiceOfPan
