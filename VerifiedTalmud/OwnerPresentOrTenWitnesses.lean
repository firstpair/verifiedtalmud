import VerifiedTalmud.Catalog
/-! 8:3:4. Comparing the two reported criteria, when the owner is present Rabbi Ila’s test alone classifies the act as robbery exactly below the ten-person threshold. With the owner absent the public threshold alone is met from ten persons onward. This compares criteria without deciding between them. -/
namespace Talmud.OwnerPresentOrTenWitnesses
open Catalog

def words : List String := ["הֵי", "דֵינוֹ", "גַנָּב", "וְהֵי", "דֵינוֹ", "גַזְלָן.", "אָמַר", "רִבִּי", "הִילָא.", "גָּנַב", "בִּפְנֵי", "עֵדִים", "גַּנָּב.", "בִּפְנֵי", "הַבְּעָלִים", "גַּזְלָן.", "רִבִּי", "זְעוּרָה", "בָעֵי.", "מֵעַתָּה", "אֲפִילוּ", "נִתְכַּוֵון", "לִגְזֵילָה", "וּלְבַעֲלֶיהָ", "אֵין", "זֶה", "גוֹזְלָן.", "וְהֵידֵינוֹ", "גוֹזְלָן", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "זְעוּרָה.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "סוֹסַרְטָא", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "עַד", "שֶׁיִּגְזְלֶנּוּ", "בִפְנֵי", "עֲשָׂרָה", "בְנֵי", "אָדָם.", "בִּנְיָין", "אָב", "שֶׁבְּכוּלָּן", "וַיִּגְזוֹל", "אֶת", "הַחֲנִית", "מִיַּד", "הַמִּצְרִי", "וַיַּהַרְגֵהוּ", "בַּחֲנִיתוֹ."]

def ownerTest (owner : Bool) := owner
def publicTest (present : Nat) := decide (10 ≤ present)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 7).take 2 = ["רִבִּי", "הִילָא."]) else
  if p = «rabbi-abahu» then decide ((words.drop 38).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 7 = ["גָּנַב", "בִּפְנֵי", "עֵדִים", "גַּנָּב.", "בִּפְנֵי", "הַבְּעָלִים", "גַּזְלָן."] ∧
     (words.drop 40).take 6 = ["עַד", "שֶׁיִּגְזְלֶנּוּ", "בִפְנֵי", "עֲשָׂרָה", "בְנֵי", "אָדָם."]) ∧
    ((ownerTest true = true ∧ publicTest n = false) ↔ n < 10) := by
  refine ⟨by decide, ?_⟩
  simp [ownerTest, publicTest]

theorem consequence (n : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 10).take 3 = ["בִּפְנֵי", "עֵדִים", "גַּנָּב."] ∧
     (words.drop 40).take 6 = ["עַד", "שֶׁיִּגְזְלֶנּוּ", "בִפְנֵי", "עֲשָׂרָה", "בְנֵי", "אָדָם."]) ∧
    ((ownerTest false = false ∧ publicTest n = true) ↔ 10 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [ownerTest, publicTest]

end Talmud.OwnerPresentOrTenWitnesses
