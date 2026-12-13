import VerifiedTalmud.Catalog
/-! 1:1:26. The independent domain and the narrow post in Rav Ḥisda’s comparison exhaust the heights of ten or more. No width fits both alternatives. Excluding the opening wide low threshold and both high cases leaves exactly a threshold narrower than four and lower than ten. -/
namespace Talmud.ThresholdLedgeDimensions
open Catalog

def words : List String := ["וְאָמַר", "רִבִּי", "יוֹסֵה.", "אִיסְקוּפָּה", "שֶׁאָמְרוּ", "רְחָבָה", "אַרְבָּעָה", "וְאֵינָהּ", "גְּבוֹהָה", "עֲשָׂרָה.", "אִין", "תֵּימַר.", "גְּבוֹהָה", "עֲשָׂרָה", "וּרְחָבָה", "אַרְבָּעָה.", "רְשׁוּת", "בִּפְנֵי", "עַצְמוֹ", "הוּא.", "אִין", "תֵּימַר.", "גְּבוֹהָה", "עֲשָׂרָה", "וְאֵינָהּ", "רְחָבָה", "אַרְבָּעָה.", "הָדָא", "דָּמַר", "רַב", "חִסְדָּא", "בְשֵׁם", "אַסִּי.", "קָנֶה", "נָעוּץ", "בִּרְשׁוּת", "הָרַבִּים", "גָּבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "מוּתָּר", "לְכָאן", "וּלְכָאן.", "וּבִלְבַד", "שֶׁלֹּא", "יַחֲלִיף.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין.", "בְּשֶׁאֵינָהּ", "לֹא", "רְחָבָה", "אַרְבָּעָה", "וְלֹא", "גְבוֹהָה", "עֲשָׂרָה."]

def ownDomain (w h : Nat) := 4 ≤ w ∧ 10 ≤ h
def post (w h : Nat) := w < 4 ∧ 10 ≤ h

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «rav-chisda» then decide ((words.drop 29).take 2 = ["רַב", "חִסְדָּא"]) else
  false

theorem textualCase (w h : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 12).take 8 = ["גְּבוֹהָה", "עֲשָׂרָה", "וּרְחָבָה", "אַרְבָּעָה.", "רְשׁוּת", "בִּפְנֵי", "עַצְמוֹ", "הוּא."] ∧
     (words.drop 22).take 5 = ["גְּבוֹהָה", "עֲשָׂרָה", "וְאֵינָהּ", "רְחָבָה", "אַרְבָּעָה."]) ∧
    ((ownDomain w h ∨ post w h ↔ 10 ≤ h) ∧ ¬(ownDomain w h ∧ post w h)) := by
  refine ⟨by decide, ?_⟩
  unfold ownDomain post
  omega

theorem consequence (w h : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 3).take 7 = ["אִיסְקוּפָּה", "שֶׁאָמְרוּ", "רְחָבָה", "אַרְבָּעָה", "וְאֵינָהּ", "גְּבוֹהָה", "עֲשָׂרָה."] ∧
     (words.drop 50).take 7 = ["בְּשֶׁאֵינָהּ", "לֹא", "רְחָבָה", "אַרְבָּעָה", "וְלֹא", "גְבוֹהָה", "עֲשָׂרָה."]) ∧
    ((¬ownDomain w h ∧ ¬post w h ∧ ¬(4 ≤ w ∧ h < 10)) ↔ w < 4 ∧ h < 10) := by
  refine ⟨by decide, ?_⟩
  unfold ownDomain post
  omega

end Talmud.ThresholdLedgeDimensions
