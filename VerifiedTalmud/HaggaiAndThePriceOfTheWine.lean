import VerifiedTalmud.Catalog
/-! 3:13:2. Model the wine solution by subtracting the prohibited share and the cloth restriction by disallowing this route where repurchase is customary. Their proceeds differ exactly for a positive residual value. If the excluded share does not exceed the total, a sale on the wine terms uniquely determines that share. The blanket exclusion of the cloth route gives no such information. -/
namespace Talmud.HaggaiAndThePriceOfTheWine
open Catalog

def words : List String := ["הלכה:", "נָטַל", "מִמֶּנָּה", "כֶרְכִּד", "כול׳.", "אָמַר", "רִבִּי", "חַגַּיי.", "כַּד", "נַחְתִּית", "מִן", "אִילְפָא", "אַשְׁכַּחִית", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "יְתִיב", "מַקְשִׁי.", "נָטַל", "הִימֶּינָּה", "כֶרְכִּד", "אָסוּר", "בַּהֲנָיָיה.", "אָרַג", "בּוֹ", "אֶת", "הַבֶּגֶד", "אָסוּר", "בַּהֲנָיָיה.", "וְתַנִּינָן.", "יִמָּכֵר", "כּוּלֹּו", "לַגּוֹי", "חוּץ", "מִדְּמֵי", "יֵין", "נֶסֶךְ", "שֶׁבּוֹ.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "חַגַּיי", "קְשָׁתָהּ", "חַגַּיי", "קִיְימָהּ.", "מַאי", "כְדוֹן.", "תַּמָּן", "אֵין", "דֶּרֶךְ", "בְּנֵי", "אָדָם", "לִיקַּח", "מִן", "הַגּוֹי.", "בְּרַם", "הָכָא", "דֶּרֶךְ", "בְּנֵי", "אָדָם", "לִיקַּח", "בֶּגֶד", "מִן", "הַגּוֹי."]

def proceeds (total forbidden : Nat) (repurchase : Bool) := if repurchase then 0 else total-forbidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 6).take 2 = ["רִבִּי", "חַגַּיי."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 13).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem textualCase (t f : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 31).take 8 = ["יִמָּכֵר", "כּוּלֹּו", "לַגּוֹי", "חוּץ", "מִדְּמֵי", "יֵין", "נֶסֶךְ", "שֶׁבּוֹ."] ∧
     (words.drop 50).take 8 = ["תַּמָּן", "אֵין", "דֶּרֶךְ", "בְּנֵי", "אָדָם", "לִיקַּח", "מִן", "הַגּוֹי."] ∧
     (words.drop 58).take 9 = ["בְּרַם", "הָכָא", "דֶּרֶךְ", "בְּנֵי", "אָדָם", "לִיקַּח", "בֶּגֶד", "מִן", "הַגּוֹי."]) ∧
    (proceeds t f false ≠ proceeds t f true ↔ f < t) := by
  refine ⟨by decide, ?_⟩
  simp [proceeds]; omega

theorem consequence (a b t : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 34).take 5 = ["חוּץ", "מִדְּמֵי", "יֵין", "נֶסֶךְ", "שֶׁבּוֹ."] ∧
     (words.drop 44).take 4 = ["חַגַּיי", "קְשָׁתָהּ", "חַגַּיי", "קִיְימָהּ."]) ∧
    (a ≤ t → b ≤ t → (proceeds t a false = proceeds t b false ↔ a = b) ∧ proceeds t a true = proceeds t b true) := by
  refine ⟨by decide, ?_⟩
  simp [proceeds] <;> omega

end Talmud.HaggaiAndThePriceOfTheWine
