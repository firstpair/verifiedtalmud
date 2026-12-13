import VerifiedTalmud.Catalog
/-! 4:6:5. Rav Naḥman bar Yaakov’s case concerns someone who has already prayed. Counting the newcomer among ten when he has found only nine falls short of the reported condition. The question of repetition under Rav’s instruction arises only after a prior prayer. It does not exclude joining for a first prayer. -/
namespace Talmud.NachmanSecondPrayer
open Catalog

def words : List String := ["רִבִּי", "שִׁילָא", "בְּשֵׁם", "רַב", "נִתְפַּלֵּל", "וּמָצָא", "עֲשָׂרָה", "בְּנֵי", "אָדָם", "מִתְפַּלְלִין", "מִתְפַּלֵּל", "עִמָּהֶן.", "רִבִּי", "זְעוֹרָא", "וְרַב", "נַחְמָן", "בַּר", "יַעֲקֹב", "הֲווּ", "יָתְבִין.", "מִן", "דְּמַצְלוּן", "אִתַּת", "צֻלוּתָא", "קָם", "רַב", "נַחְמָן", "בַּר", "יַעֲקֹב", "מַצְלִיא.", "אֲמַר", "לֵיהּ", "רִבִּי", "זְעוֹרָא", "וְלָא", "כְבָר", "צְלִונָן.", "אֲמַר", "לֵיהּ", "מַצְלִי", "אֲנָא", "וַחֲזַר", "וּמַצְלִי.", "דָּמַר", "רִבִּי", "שִׁילָא", "בְּשֵׁם", "רַב", "נִתְפַּלֵּל", "וּמָצָא", "עֲשָׂרָה", "בְּנֵי", "אָדָם", "מִתְפַּלְלִין", "מִתְפַּלֵּל", "עִמָּהֶן."]

def repeatCase (already : Bool) (others : Nat) := already = true ∧ 10 ≤ others

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["בְּשֵׁם", "רַב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 25).take 4 = ["רַב", "נַחְמָן", "בַּר", "יַעֲקֹב"]) else
  if p = «rav-zera» then decide ((words.drop 12).take 2 = ["רִבִּי", "זְעוֹרָא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 8 = ["נִתְפַּלֵּל", "וּמָצָא", "עֲשָׂרָה", "בְּנֵי", "אָדָם", "מִתְפַּלְלִין", "מִתְפַּלֵּל", "עִמָּהֶן."] ∧
     (words.drop 34).take 3 = ["וְלָא", "כְבָר", "צְלִונָן."]) ∧
    ((¬ repeatCase true n ∧ repeatCase true (n+1)) ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  unfold repeatCase
  simp only [true_and]
  omega

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 39).take 4 = ["מַצְלִי", "אֲנָא", "וַחֲזַר", "וּמַצְלִי."] ∧
     (words.drop 2).take 10 = ["בְּשֵׁם", "רַב", "נִתְפַּלֵּל", "וּמָצָא", "עֲשָׂרָה", "בְּנֵי", "אָדָם", "מִתְפַּלְלִין", "מִתְפַּלֵּל", "עִמָּהֶן."]) ∧
    (repeatCase a 10 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  simp [repeatCase]

end Talmud.NachmanSecondPrayer
