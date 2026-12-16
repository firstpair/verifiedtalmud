import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:5:7. The narrative opens with a single question naming Zibeon and Anah together. The same two-word question introduces a different actor in the answering episode. The parallel concerns the narrative form. -/
namespace Talmud.TheTwoQuestionsAboutZibeonAndAnah
open Catalog

def words : List String := ["מַה", "עָשָׂה", "צִבְעוֹן", "וַעֲנָה.", "זִימֵּן", "חֲמוֹרָה", "וְהֶעֱלָה", "עָלֶיהָ", "סוּס", "זָכָר", "וְיָצָא", "מֵהֶן", "פִּרְדָּה.", "אָמַר", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לָהֶם.", "אַתֶּם", "הֵבֵאתֶם", "לְעוֹלָם", "דָּבָר", "שֶׁהוּא", "מַזִּיקָן", "אַף", "אֲנִי", "מֵבִיא", "עַל", "אוֹתוֹ", "הָאִישׁ", "דָּבָר", "שֶׁהוּא", "מַזִּיקוֹ.", "מַה", "עָשָׂה", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "זִימֵּן", "חֲכִינָה", "וְהֶעֱלָה", "עָלֶיהָ", "חַרְדּוֹן", "וְיָצָא", "מִמֶּנָּה", "חֲבַרְבָּר.", "מִיָּמָיו", "לֹא", "יֹאמַר", "לְךָ", "אָדָם", "שֶׁעָקְצוֹ", "חֲבַרְבָּר", "וְחָיָה.", "נָשְׁכוֹ", "כֶּלֶב", "שׁוֹטֶה", "וְחָיָה.", "שֶׁבַּעֲטָתוֹ", "פִּרְדָּה", "וְחָיָה.", "וּבִלְבַד", "פִּירְדָּה", "לְבָנָה."]

abbrev questions363 := ((words.take 4), (words.drop 33).take 5)

def inPassage (p : Person) : Bool :=
  if p = «zibeon-son-of-seir» then decide ((words.drop 2).take 1 = ["צִבְעוֹן"]) else
  if p = «anah-son-of-zibeon» then decide ((words.drop 3).take 1 = ["וַעֲנָה."]) else
  false

theorem textualCase  :
    (inPassage «zibeon-son-of-seir» = true ∧
     inPassage «anah-son-of-zibeon» = true ∧
     (words.drop 0).take 4 = ["מַה", "עָשָׂה", "צִבְעוֹן", "וַעֲנָה."]) ∧
    (questions363.1.drop 2 = ["צִבְעוֹן","וַעֲנָה."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «zibeon-son-of-seir» = true ∧
     inPassage «anah-son-of-zibeon» = true ∧
     (words.drop 33).take 5 = ["מַה", "עָשָׂה", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא"]) ∧
    (questions363.1.take 2 = questions363.2.take 2 ∧ questions363.2.drop 2 = ["הַקָּדוֹשׁ","בָּרוּךְ","הוּא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoQuestionsAboutZibeonAndAnah
