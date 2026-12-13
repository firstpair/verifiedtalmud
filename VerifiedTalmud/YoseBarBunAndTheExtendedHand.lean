import VerifiedTalmud.Catalog
/-! 1:1:16. The proposed explanation uses a width of four. The closing distinction uses height above or below ten. Excluding exactly ten, the two tests differ in precisely the wide low and narrow high cases. If low and high instances can have the same width, even an arbitrary rule using only width cannot match the closing distinction. Heights nine and eleven witness the obstruction at every width. -/
namespace Talmud.YoseBarBunAndTheExtendedHand
open Catalog

def words : List String := ["הָיָה", "עוֹמֵד", "בִּפְנִים", "וְיָדוֹ", "מְלֵיאָה", "פֵירוֹת", "פְּשׁוּטָה", "לַחוּץ", "וְקִדֵּשׁ", "עָלָיו", "הַיּוֹם", "אָסוּר", "לַהֲחֲזִירָהּ.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "בָּא.", "כְּמָאן", "דָּמַר.", "אָסוּר", "לָהִשְׁתַּמֵּשׁ", "בַּאֲוֵיר", "עֲשָׂרָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "מוּתָּר.", "הֲווּן", "בָּעֵיי", "מֵימַר.", "מָאן", "דָּמַר", "מוּתָּר.", "בְּשֶׁיֵּשׁ", "שָׁם", "רוֹחַב", "אַרְבָּעָה.", "וּמָאן", "דָּמַר", "אָסוּר", "בְּשֶׁאֵין", "שָׁם", "רוֹחַב", "אַרְבָּעָה.", "אַמָר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "בֵּין", "זֶה", "וּבֵין", "זֶה", "אָסוּר.", "כְּמָאן", "דָּמַר.", "אָסוּר", "לְהִשְׁתַּמֵּשׁ", "בַּאֲוֵיר", "עֲשָׂרָה.", "מַיי", "כְדוֹן.", "מָאן", "דָּמַר.", "אָסוּר.", "לְמַטָּה", "מֵעֲשָׂרָה.", "וּמָאן", "דָּמַר", "מוּתָּר.", "לְמַעֲלָה", "מֵעֲשָׂרָה."]

def wide (w : Nat) := 4 ≤ w
def high (h : Nat) := 10 < h

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 46).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (h w : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 34).take 4 = ["בְּשֶׁיֵּשׁ", "שָׁם", "רוֹחַב", "אַרְבָּעָה."] ∧
     (words.drop 41).take 4 = ["בְּשֶׁאֵין", "שָׁם", "רוֹחַב", "אַרְבָּעָה."] ∧
     (words.drop 66).take 2 = ["לְמַטָּה", "מֵעֲשָׂרָה."] ∧
     (words.drop 71).take 2 = ["לְמַעֲלָה", "מֵעֲשָׂרָה."]) ∧
    (h ≠ 10 → ((wide w ↔ ¬ high h) ↔ (4 ≤ w ∧ h < 10) ∨ (w < 4 ∧ 10 < h))) := by
  refine ⟨by decide, ?_⟩
  unfold wide high
  omega

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 45).take 5 = ["אַמָר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."] ∧
     (words.drop 50).take 5 = ["בֵּין", "זֶה", "וּבֵין", "זֶה", "אָסוּר."] ∧
     (words.drop 71).take 2 = ["לְמַעֲלָה", "מֵעֲשָׂרָה."]) ∧
    (¬ ∃ f : Nat → Prop, ∀ w h, h ≠ 10 → (f w ↔ high h)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,k⟩; have a := k 4 9 (by decide); have b := k 4 11 (by decide); have e := a.mp (b.mpr (by unfold high; decide)); exact (by decide : ¬ (10 < 9)) e

end Talmud.YoseBarBunAndTheExtendedHand
