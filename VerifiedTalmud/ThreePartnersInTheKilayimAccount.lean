import VerifiedTalmud.Catalog
/-! 8:3:7. Represent the ancient account as a classification of the text’s nine terms. This makes no claim about human physiology. Use one witness from each list, with breath representing the third group. -/
namespace Talmud.ThreePartnersInTheKilayimAccount
open Catalog

def words : List String := ["הַלּוֹבֶן", "מִן", "הָאִישׁ", "שֶׁמִּמֶּנּוּ", "מוֹחַ", "וַעֲצָמוֹת", "וְהַגִּידִים.", "וְהַאוֹדֶם", "מִן", "הָאִשָּׁה", "שֶׁמִּמֶּנָּה", "הָעוֹר", "וְהַבָּשָׂר", "וְהַדָּם.", "וְהָרוּחַ", "וְהַנֶּפֶשׁ", "וְהַנְּשָׁמָה", "מִשֶּׁל", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "וּשְׁלָשְׁתָּן", "שׁוּתָפִין", "בּוֹ."]

inductive Part1097 where
  | brain | bones | sinews | skin | flesh | blood | breath | life | soul
  deriving DecidableEq
inductive Origin1097 where
  | male | female | divine
  deriving DecidableEq
open Part1097 Origin1097
def source1097 : Part1097 → Origin1097
  | brain | bones | sinews => male
  | skin | flesh | blood => female
  | breath | life | soul => divine

theorem textualCase (p : Part1097) :
    ((words.drop 0).take 14 = ["הַלּוֹבֶן", "מִן", "הָאִישׁ", "שֶׁמִּמֶּנּוּ", "מוֹחַ", "וַעֲצָמוֹת", "וְהַגִּידִים.", "וְהַאוֹדֶם", "מִן", "הָאִשָּׁה", "שֶׁמִּמֶּנָּה", "הָעוֹר", "וְהַבָּשָׂר", "וְהַדָּם."]) ∧
    ((source1097 p = male ↔ p ∈ [brain,bones,sinews]) ∧ (source1097 p = female ↔ p ∈ [skin,flesh,blood])) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 14).take 10 = ["וְהָרוּחַ", "וְהַנֶּפֶשׁ", "וְהַנְּשָׁמָה", "מִשֶּׁל", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "וּשְׁלָשְׁתָּן", "שׁוּתָפִין", "בּוֹ."]) ∧
    (∀ o : Origin1097, ∃ p : Part1097, source1097 p = o) := by
  refine ⟨by decide, ?_⟩
  intro o
  cases o
  · exact ⟨brain,rfl⟩
  · exact ⟨skin,rfl⟩
  · exact ⟨breath,rfl⟩

end Talmud.ThreePartnersInTheKilayimAccount
