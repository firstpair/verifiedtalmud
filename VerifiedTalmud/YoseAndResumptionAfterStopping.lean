import VerifiedTalmud.Catalog
/-! 6:5:6. Under the attribution reported by Rabbi Yoḥanan, the two positions diverge only after stopping and only on something that does not prevent completion. Giving the unfinished part essential status changes the answer exactly under the narrower rule after an interruption. -/
namespace Talmud.YoseAndResumptionAfterStopping
open Catalog

def words : List String := ["פִּירֵשׁ", "אֵינוֹ", "חוֹזֵר", "אֶלָּא", "עַל", "צִיצִין", "הַמְעַכְּבִין", "אֶת", "הַמִּילָה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "דִּבְרֵי", "רִבִּי", "יוֹסֵי.", "אֲפִילוּ", "פִירֵשׁ", "חוֹזֵר", "אֲף", "עַל", "הַצִּיצִין", "שֶׁאֵין", "מְעַכְּבִין", "אֶת", "הַמִּילָה.", "הֵיידֵין", "רִבִּי", "יוֹסֵי.", "הֵהוּא", "דְתַנִּינָן.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "יוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁלְחַג", "שֶׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת", "שָׁכַח", "וְהוֹצִיא", "אֶת", "הַלּוּלָב", "בִּרְשׁוּת", "הָרַבִּים.", "פָּטוּר.", "מִפְּנֵי", "שֶׁהוֹצִיאוֹ", "בִרְשׁוּת.", "אַף", "בְּסַכִּין", "שֶׁלְמִילָה", "כֵן.", "אַף", "בְּמַצָּה", "כֵן.", "מִן", "מַה", "דְאָמַר", "רִבִּי", "יוֹחָנָן.", "דִּבְרֵי", "רִבִּי", "יוֹסֵי.", "אֲפִילוּ", "פִירֵשׁ", "וְחָזַר", "אֲפִילוּ", "עַל", "הַצִּיצִין", "שֶׁאֵין", "מְעַכְּבִין", "אֶת", "הַמִּילָה.", "הָדָא", "אָמְרָה.", "אֲף", "בְּסַכִּין", "שֶׁלְמִילָה", "כֵּן.", "אֲף", "בְּמַצָּה", "כֵן."]

def returnAllowed (stopped essential yose : Bool) := !stopped || essential || yose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 9 = ["פִּירֵשׁ", "אֵינוֹ", "חוֹזֵר", "אֶלָּא", "עַל", "צִיצִין", "הַמְעַכְּבִין", "אֶת", "הַמִּילָה."] ∧
     (words.drop 15).take 10 = ["אֲפִילוּ", "פִירֵשׁ", "חוֹזֵר", "אֲף", "עַל", "הַצִּיצִין", "שֶׁאֵין", "מְעַכְּבִין", "אֶת", "הַמִּילָה."]) ∧
    (returnAllowed s e true ≠ returnAllowed s e false ↔ s = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (s y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 3 = ["דִּבְרֵי", "רִבִּי", "יוֹסֵי."] ∧
     (words.drop 65).take 10 = ["אֲפִילוּ", "פִירֵשׁ", "וְחָזַר", "אֲפִילוּ", "עַל", "הַצִּיצִין", "שֶׁאֵין", "מְעַכְּבִין", "אֶת", "הַמִּילָה."]) ∧
    (returnAllowed s true y ≠ returnAllowed s false y ↔ s = true ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

end Talmud.YoseAndResumptionAfterStopping
