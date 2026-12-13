import VerifiedTalmud.Catalog
/-! 10:3:3. Rabbi Yehoshua ben Levi cites Eleazar’s office. Under a hypothetical rule exempting everyone above a threshold, a chief below that threshold leaves no subordinate exempt. Represent the two examples as service despite rank. A threshold consistent with both examples must be above the higher of their ranks, without requiring an order between those ranks. -/
namespace Talmud.EleazarAndServiceInTheKingsPalace
open Catalog

def words : List String := ["אִין", "תֹּאמַר", "שֶׁהָיָה", "קָטָן.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוֵי.", "כְּתוּב", "וּנְשִׂיא", "נְשִׂיאֵי", "הַלֵּוֵי", "אֶלְעָזָר", "בֶּן", "אַהֲרֹן", "הַכֹּהֵן.", "דּוּךּ", "דּוּכָּנִים", "הָיָה.", "רִבִּי", "יְהוּדְה", "בִּירְבִּי", "אָמַר.", "מַרְכָּל", "הָיָה.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "וְלָמָּה", "נִקְרָא", "שְׁמוֹ", "מַרְכָּל.", "שֶׁהָיָה", "מַר", "עַל", "הַכֹּל.", "אֶלָּא", "שֶׁאֵין", "גְּדוּלָּה", "בְפַּלַטִין", "שֵׁלְּמֶלֶךְ.", "אָמַר", "רִבִּי", "לֵוִי.", "כְּתִיב", "וְלָבַשׁ", "הַכֹּהֵן", "מִדּוֹ", "בַד..", "וְהֵרִים", "אֶת", "הַדֶּשֶׁן.", "אֶלָּא", "שֶׁאֵין", "גְּדוּלָּה", "בְפַּלַטִין", "שֵׁלְּמֶלֶךְ."]

def exemptByRank (rank threshold : Nat) := threshold ≤ rank

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוֵי."]) else
  if p = «elazar» then decide ((words.drop 13).take 1 = ["אֶלְעָזָר"]) else
  if p = «aaron» then decide ((words.drop 15).take 1 = ["אַהֲרֹן"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 27).take 2 = ["רִבִּי", "חִיָיה."]) else
  if p = «rabbi-levi» then decide ((words.drop 43).take 2 = ["רִבִּי", "לֵוִי."]) else
  false

theorem textualCase (chief t : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «elazar» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 13).take 4 = ["אֶלְעָזָר", "בֶּן", "אַהֲרֹן", "הַכֹּהֵן."] ∧
     (words.drop 33).take 4 = ["שֶׁהָיָה", "מַר", "עַל", "הַכֹּל."] ∧
     (words.drop 37).take 5 = ["אֶלָּא", "שֶׁאֵין", "גְּדוּלָּה", "בְפַּלַטִין", "שֵׁלְּמֶלֶךְ."]) ∧
    ((∀ i, i ≤ chief → ¬ exemptByRank i t) ↔ ¬ exemptByRank chief t) := by
  refine ⟨by decide, ?_⟩
  unfold exemptByRank
  constructor
  · intro h; exact h chief (by omega)
  · intro h i hi; omega

theorem consequence (a b t : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «elazar» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 50).take 3 = ["וְהֵרִים", "אֶת", "הַדֶּשֶׁן."] ∧
     (words.drop 37).take 5 = ["אֶלָּא", "שֶׁאֵין", "גְּדוּלָּה", "בְפַּלַטִין", "שֵׁלְּמֶלֶךְ."]) ∧
    ((¬ exemptByRank a t ∧ ¬ exemptByRank b t) ↔ max a b < t) := by
  refine ⟨by decide, ?_⟩
  unfold exemptByRank; omega

end Talmud.EleazarAndServiceInTheKingsPalace
