import VerifiedTalmud.Catalog
/-! 1:9:2. If lack of intent to root is held fixed, Rabbi Yoḥanan’s wider reading adds only the unlisted kinds. With intent to root, neither modeled exemption applies. The example attributed to Rabbi Ḥiyya concerns listed vegetables. The two tests agree on every such example even though they need not agree outside the list. -/
namespace Talmud.BunchedRootsAndIntent
open Catalog

def words : List String := ["הלכה:", "חִזְקִיָּה", "אָמַר", "לֹא", "שָׁנוּ", "אֶלָּא", "לֶפֶת", "וּצְנוֹנוֹת", "הָא", "שְׁאָר", "דְּבָרִים", "לֹא.", "רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא", "שַׁנְיָיא", "הִיא", "לֶפֶת", "הִיא", "צְנוֹנוֹת", "הִיא", "שְׁאָר", "כָּל", "הַדְּבָרִים.", "מַה", "נָן", "קַיָימִין", "אִי", "מִשּׁוּם", "זְרָעִים", "בְּאִילָן", "לָמָּה", "לִי", "גֶּפֶן", "וּצְנוֹנוֹת", "אֲפִילוּ", "שְׁאָר", "כָּל", "הַדְּבָרִים", "הָאֵילּוּ.", "אִי", "מִשּׁוּם", "שֶׁאֵינוֹ", "רוֹצֶה", "בְּהַשְׁרָשָׁתָן", "לָמָּה", "לִי", "לֶפֶת", "וּצְנוֹנוֹת", "אֲפִילוּ", "שְׁאָר", "כָּל", "הַדְּבָרִים.", "מִן", "מַה", "דְּתַּנֵּי", "רִבִּי", "חִיָיא", "כְּגוֹן", "אֲגוּדָה", "שֶׁל", "לֶפֶת", "וַאֲגוּדָה", "שֶׁל", "צְנוֹנוֹת.", "הֲוֵי", "לֵית", "טַעֲמָא", "דְּלֹא", "מִשּׁוּם", "שֶׁאֵינוֹ", "רוֹצֶה", "בְּהַשְׁרָשָׁתָן."]

def narrow (listed wantsRoots : Bool) := listed && !wantsRoots
def broad (_listed wantsRoots : Bool) := !wantsRoots

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 57).take 2 = ["רִבִּי", "חִיָיא"]) else
  false

theorem textualCase (l r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 3).take 9 = ["לֹא", "שָׁנוּ", "אֶלָּא", "לֶפֶת", "וּצְנוֹנוֹת", "הָא", "שְׁאָר", "דְּבָרִים", "לֹא."] ∧
     (words.drop 12).take 13 = ["רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא", "שַׁנְיָיא", "הִיא", "לֶפֶת", "הִיא", "צְנוֹנוֹת", "הִיא", "שְׁאָר", "כָּל", "הַדְּבָרִים."]) ∧
    (narrow l r ≠ broad l r ↔ l = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 59).take 7 = ["כְּגוֹן", "אֲגוּדָה", "שֶׁל", "לֶפֶת", "וַאֲגוּדָה", "שֶׁל", "צְנוֹנוֹת."] ∧
     (words.drop 66).take 8 = ["הֲוֵי", "לֵית", "טַעֲמָא", "דְּלֹא", "מִשּׁוּם", "שֶׁאֵינוֹ", "רוֹצֶה", "בְּהַשְׁרָשָׁתָן."]) ∧
    (narrow true r = broad true r ∧ narrow false false ≠ broad false false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BunchedRootsAndIntent
