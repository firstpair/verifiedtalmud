import VerifiedTalmud.Catalog
/-! 2:1:4. Compare two independent attestations with a count that includes the messenger’s own statement. If the messenger is counted once, the two tests differ only with one other witness. This tests independence, without deciding the legal sufficiency of the different forms of testimony. A two-person threshold can survive the loss of any one independent witness only with at least three initially. In particular the pair described for the other signature cannot lose even one. -/
namespace Talmud.AbbaAndTheSecondWitness
open Catalog

def words : List String := ["רִבִּי", "אֶלְעָזָר", "אָמַר.", "רִּבִּי", "אָבִין", "בָּעֵי.", "אָמַר.", "בְּפָנַיי", "נִכְתַּב", "וּבְפָנַיי", "נֶחְתַּם", "בְּעֵד", "אֶחָד.", "וּשְׁנַיִם", "מֵעִידִין", "עַל", "חֲתִימַת", "הָעֵד", "הַשֵּׁינִי.", "אָמַר", "רִבִּי", "אִמִּי", "בַּבְלָיָיא.", "אֵין", "כָּשֵׁר", "אֶלָּא", "זֶה.", "רִבִּי", "אַבָּא", "לֹא", "אָמַר", "כָּךְ", "אֶלָּא.", "אָמַר.", "בְּפָנַיי", "נִכְתַּב", "וּבְפָנַיי", "נִתְחַתֵּם", "בְּעֵד", "אֶחָד", "וַאֲנִי", "הוּא", "הָעֵד", "הַשֵּׁינִי.", "נַעֲשֶׂה", "כְנוֹגֵעַ", "בְּעֵדוּתוֹ."]

def externalEnough (others : Nat) := decide (2 ≤ others)
def withSender (others : Nat) (self : Bool) := decide (2 ≤ others + self.toNat)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 27).take 2 = ["רִבִּי", "אַבָּא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 20).take 3 = ["רִבִּי", "אִמִּי", "בַּבְלָיָיא."]) else
  false

theorem textualCase (n : Nat) (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 13).take 6 = ["וּשְׁנַיִם", "מֵעִידִין", "עַל", "חֲתִימַת", "הָעֵד", "הַשֵּׁינִי."] ∧
     (words.drop 40).take 4 = ["וַאֲנִי", "הוּא", "הָעֵד", "הַשֵּׁינִי."] ∧
     (words.drop 44).take 3 = ["נַעֲשֶׂה", "כְנוֹגֵעַ", "בְּעֵדוּתוֹ."]) ∧
    (externalEnough n ≠ withSender n s ↔ n = 1 ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [externalEnough,withSender] <;> omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 7).take 6 = ["בְּפָנַיי", "נִכְתַּב", "וּבְפָנַיי", "נֶחְתַּם", "בְּעֵד", "אֶחָד."] ∧
     (words.drop 13).take 6 = ["וּשְׁנַיִם", "מֵעִידִין", "עַל", "חֲתִימַת", "הָעֵד", "הַשֵּׁינִי."]) ∧
    ((externalEnough n = true ∧ externalEnough (n-1) = true) ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [externalEnough]; omega

end Talmud.AbbaAndTheSecondWitness
