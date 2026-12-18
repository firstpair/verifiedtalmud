import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12:1:17. Use zero for the foot and one for the permitted extension below the knee. Higher levels are excluded. Aaron occurs in the comparison with washing. Kahana’s objection concerns spatial language. Kahana is indexed without choosing a namesake. Model the comparison with the basin by allowing an apparent alignment from a viewpoint. This tests the objection separately from the final legal boundary. -/
namespace Talmud.AboveTheFootAndBetweenTheBuildings
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָא.", "בְּקוֹשֵׁר", "מִן", "הָאַרְכּוּבָּה", "וּלְמַטָּן", "כְּשֵׁירָה.", "מִן", "הָאַרְכּוּבָּה", "וּלְמַעֲלַן", "פְּסוּלָה.", "כְּתִיב", "וְרָחֲצוּ", "אַהֲרֹן", "וּבָנָיו", "מִמֶּנּוּ", "אֶת", "יְדֵיהֶם", "וְאֶת", "רַגְלֵיהֶם.", "וְתַנֵּי", "עֲלָהּ.", "בְּיָד", "עַד", "הַפֶּרֶק", "וּבְרֶגֶל", "עַד", "הַסּוֹבָךְ.", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "שַׁנְיָיא", "הִיא", "דִכְתִיב", "מֵעַל", "רַגְלוֹ.", "מֵעַתָּה", "אֲפִילוּ", "מִן", "הָאַרְכּוּבָּה", "וּלְמַעֲלַן", "תְּהֵא", "כְשֵׁירָה.", "שַׁנְיָיא", "הִיא", "דִכְתִיב", "מֵעַל", "רַגְלוֹ.", "מֵעַל", "רַגְלוֹ", "וְלֹא", "מִמַּעַל", "דִּמְעַל", "רַגְלוֹ.", "הָתִיב", "כַּהֲנָא.", "וְהָא", "כְתִיב", "וּבְשִׁלְיָיתָהּ", "הַיּוֹצֵאת", "מִבֵּין", "רַגְלֶיהָ.", "וְכִי", "מִבֵּין", "רַגְלֶיהָ", "הִיא", "יוֹצֵאת.", "אֶלָּא", "נִרְאֵית", "כְּמִבֵּין", "רַגְלֶיהָ.", "כְּהַהִיא", "דְתַנִּינָן", "תַּמָּן.", "כִּיוֹר", "הוּא", "בֵין", "הָאוּלָּם", "וְלַמִּזְבֵּחַ", "וּמָשׁוּךְ", "כְּלַפֵּי", "דָרוֹם.", "וְכִי", "מִבֵּין", "הָאוּלָּם", "וְלַמִּזְבֵּחַ", "הָיְתָה", "נָתוּן.", "אֶלָּא", "נִרְאֶה", "כְּבֵין", "הָאוּלָּם", "וְלַמִּזְבֵּחַ."]

abbrev permitted1855 (level : Nat) := level ≤ 1
abbrev appears1855 (literal perspective : Bool) := literal || perspective

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 13).take 1 = ["אַהֲרֹן"]) else
  if p = «kahana-unspecified-yerushalmi» then decide ((words.drop 55).take 2 = ["הָתִיב", "כַּהֲנָא."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «aaron» = true ∧
     inPassage «kahana-unspecified-yerushalmi» = true ∧
     (words.drop 2).take 9 = ["בְּקוֹשֵׁר", "מִן", "הָאַרְכּוּבָּה", "וּלְמַטָּן", "כְּשֵׁירָה.", "מִן", "הָאַרְכּוּבָּה", "וּלְמַעֲלַן", "פְּסוּלָה."] ∧
     (words.drop 49).take 6 = ["מֵעַל", "רַגְלוֹ", "וְלֹא", "מִמַּעַל", "דִּמְעַל", "רַגְלוֹ."]) ∧
    ((permitted1855 n ∧ ¬ permitted1855 (n+1)) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold permitted1855
  omega

theorem consequence (l p : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «kahana-unspecified-yerushalmi» = true ∧
     (words.drop 55).take 2 = ["הָתִיב", "כַּהֲנָא."] ∧
     (words.drop 89).take 5 = ["אֶלָּא", "נִרְאֶה", "כְּבֵין", "הָאוּלָּם", "וְלַמִּזְבֵּחַ."]) ∧
    (appears1855 l p ≠ l ↔ l = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.AboveTheFootAndBetweenTheBuildings
