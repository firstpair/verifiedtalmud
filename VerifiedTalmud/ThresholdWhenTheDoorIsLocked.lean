import VerifiedTalmud.Catalog
/-! 1:1:27. Status 0 is all outside, 1 half inside and half outside, 2 all inside. With the door locked everyone holds it is all outside. Others say an open door makes it all inside; Rebbi Nathan says half inside and half outside. -/
namespace Talmud.ThresholdWhenTheDoorIsLocked
open Catalog

def words : List String := ["אִיסְקוּפָּה", "שֶׁלִּפְנֵי", "הַפֶּתַח.", "אֲחֵרִים", "אוֹמְרִים.", "כָּל", "זְמַן", "שֶׁהַפֶּתַח", "פָּתוּחַ", "כּוּלָּהּ", "כְּלִפְנִים.", "נָעוּל", "כּוּלָּהּ", "כִּלְחוּץ.", "מָה", "אֲנָן", "קַיָימִין.", "אִם", "בִּמְקוּרָה", "אֲפִילוּ", "נָעוּל", "כּוּלָּהּ", "כְּלִפְנִים.", "אִם", "בְּשֶׁאֵינָהּ", "מְקוּרָה", "אֲפִילוּ", "פָּתוּחַ", "כּוּלָּהּ", "כִּלְחוּץ.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין.", "בְּשֶׁחֶצְיָיהּ", "מְקוּרָה", "וְחֶצְיָיהּ", "אֵינָהּ", "מְקוּרָה.", "מָהוּ", "נָעוּל", "כּוּלָּהּ", "כִּלְחוּץ.", "מוּתָּר", "לְהִשְׁתַּמֵּשׁ", "מִתּוֹכָהּ", "לַחוּץ", "וּמִן", "הַחוּץ", "לְתוֹכָהּ.", "בְּשֶׁהָיָה", "בַפֶּתַח", "חוֹר", "אָסוּר", "לְהִשְׁתַּמֵּשׁ", "מִתּוֹכָהּ", "לַחוֹר", "וּמִן", "הַחוֹר", "לְתוֹכָהּ.", "רִבִּי", "נָתָן", "אוֹמֵר.", "נָעוּל", "כּוּלָּהּ", "כִּלְחוּץ.", "פָּתוּחַ", "חֶצְיָיהּ", "כְּלִפְנִים", "וְחֶצְיָיהּ", "כִּלְחוּץ.", "וְלֹא", "כֵן", "סָבְרִנָן", "מֵימַר.", "אַסְקוּפָּה", "אַרְבָּעָה", "מֵאַחַר", "שֶׁיִּנְעַל", "הַפֶּתַח", "כּוּלָּהּ", "כִּלְחוּץ.", "אַף", "כְּשֶׁהַפֶּתַח", "פָּתוּחַ", "חֶצְיָיהּ", "כְּלִפְנִים", "וְחֶצְיָיהּ", "כִּלְחוּץ."]

abbrev thresholdStatus (p : Person) (doorOpen : Bool) : Nat := if !doorOpen then 0 else if p = «rabbi-natan-habavli» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 60).take 2 = ["רִבִּי", "נָתָן"]) else
  false

theorem textualCase (p : Person) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 11).take 3 = ["נָעוּל", "כּוּלָּהּ", "כִּלְחוּץ."]) ∧
    (thresholdStatus p false = 0) := by
  refine ⟨by decide, ?_⟩
  simp [thresholdStatus]

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 66).take 5 = ["פָּתוּחַ", "חֶצְיָיהּ", "כְּלִפְנִים", "וְחֶצְיָיהּ", "כִּלְחוּץ."]) ∧
    (thresholdStatus «rabbi-natan-habavli» true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThresholdWhenTheDoorIsLocked
