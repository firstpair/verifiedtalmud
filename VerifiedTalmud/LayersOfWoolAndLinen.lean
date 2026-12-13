import VerifiedTalmud.Catalog
/-! 9:4:6. In Rabbi Ila’s case, the lower layer cannot be removed before the upper one. At every intermediate step after removal of the lower one, the upper one must already be off. Reversing the order of the garments reverses the required precedence. No removal sequence satisfies both strict orderings. -/
namespace Talmud.LayersOfWoolAndLinen
open Catalog

def words : List String := ["בְּעוֹן", "קוֹמֵי", "רִבִּי", "לָא.", "מַהוּ", "מֵיחוֹט", "מְסָאנֵיהּ", "דְּכִיתָּן.", "אֲמַר", "לוֹן", "בְּגִין", "דְּרִבִּי", "זְעִירָא.", "דְּרִבִּי", "זְעִירָא", "אָמַר", "אָסוּר.", "מוֹדֶה", "רִבִּי", "אִילָּא", "בָּהֵן", "דְּיִלְבַּשׁ", "דַּרְדְּסִין", "דַּעֲמַר", "עַל", "גַּבֵּי", "דַּרְדְּסִין", "דְּכִיתָּן", "דְּהוּא", "אָסוּר.", "דְּלָא", "שְׁלַח", "עִילֵּיָיא", "לָא", "שְׁלַח", "אַרְעֲיֵיא.", "אָבוֹי", "דְּרַב", "סַפְרָא", "שְׁאַל", "לְרִבִּי", "זְעִירָא", "מַהוּ", "מִיתַּן", "פְּרִיטִין", "גַּו", "גּוּלְתָה", "וּמִיקְטְרִינוֹן", "בְּחוּט", "דְּכִיתָּן.", "מַהוּ", "מִיתַּן", "פְּרִיטִין", "גַּו", "סַדִּינֵיהּ", "וּמִיקְטְרִינוֹן", "בְּחוּט", "דַּעֲמַר.", "אָמַר", "לֵיהּ", "חֲכַם", "רִבִּי", "לְרַב", "הוּנָא.", "דְּרַב", "הוּנָא", "אָמַר", "אָסוּר.", "רִבִּי", "אֲבִינָא", "אָמַר", "אָסוּר.", "שְׁמוּאֵל", "אָמַר", "מוּתָּר.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יַסָּא", "אָמַר", "מוּתָּר."]

def removable (inner outer : Nat) := outer < inner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 18).take 2 = ["רִבִּי", "אִילָּא"]) else
  if p = «rav-zera» then decide ((words.drop 40).take 2 = ["לְרִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (i o t : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 17).take 13 = ["מוֹדֶה", "רִבִּי", "אִילָּא", "בָּהֵן", "דְּיִלְבַּשׁ", "דַּרְדְּסִין", "דַּעֲמַר", "עַל", "גַּבֵּי", "דַּרְדְּסִין", "דְּכִיתָּן", "דְּהוּא", "אָסוּר."] ∧
     (words.drop 30).take 6 = ["דְּלָא", "שְׁלַח", "עִילֵּיָיא", "לָא", "שְׁלַח", "אַרְעֲיֵיא."]) ∧
    (removable i o → i ≤ t → o < t) := by
  refine ⟨by decide, ?_⟩
  unfold removable
  omega

theorem consequence (i o : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 30).take 6 = ["דְּלָא", "שְׁלַח", "עִילֵּיָיא", "לָא", "שְׁלַח", "אַרְעֲיֵיא."]) ∧
    (removable i o → ¬ removable o i) := by
  refine ⟨by decide, ?_⟩
  unfold removable
  omega

end Talmud.LayersOfWoolAndLinen
