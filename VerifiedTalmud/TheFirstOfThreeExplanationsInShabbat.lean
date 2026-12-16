import VerifiedTalmud.Catalog
/-! 2:6:10. Model the order of the aggadic exposition. This paragraph returns to the first item alone, before the continuation turns to the others. The paragraph describes Adam through the image of blood and names Eve in the following causal clause. The model records the literary attribution without endorsing the passage’s account of blame. -/
namespace Talmud.TheFirstOfThreeExplanationsInShabbat
open Catalog

def words : List String := ["עַל", "שֶׁאֵינָן", "זְהִירוֹת", "בַּנִּדָּה", "וּבַחַלָּה", "וּבְהַדְלָקַת", "הַנֵּר.", "אָדָם", "הָרִאשׁוֹן", "דָּמוֹ", "שֶׁל", "עוֹלָם.", "דִּכְתִיב", "וְאֵיד", "יַעֲלֶה", "מִן", "הָאָרֶץ.", "וְגָרְמָה", "לוֹ", "חַוָּה", "מִיתָה.", "לְפִיכָךְ", "מָסְרוּ", "מִצְוַת", "נִדָּה", "לָאִשָּׁה."]

inductive Duty1179 where
  | niddah | hallah | lamp
  deriving DecidableEq
open Duty1179
abbrev listed1179 := [niddah,hallah,lamp]
abbrev roles1179 := [«adam»,«eve»]

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 7).take 2 = ["אָדָם", "הָרִאשׁוֹן"]) else
  if p = «eve» then decide ((words.drop 19).take 1 = ["חַוָּה"]) else
  false

theorem textualCase  :
    (inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     (words.drop 0).take 7 = ["עַל", "שֶׁאֵינָן", "זְהִירוֹת", "בַּנִּדָּה", "וּבַחַלָּה", "וּבְהַדְלָקַת", "הַנֵּר."] ∧
     (words.drop 21).take 5 = ["לְפִיכָךְ", "מָסְרוּ", "מִצְוַת", "נִדָּה", "לָאִשָּׁה."]) ∧
    (listed1179.head? = some niddah ∧ listed1179.tail = [hallah,lamp]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     (words.drop 7).take 5 = ["אָדָם", "הָרִאשׁוֹן", "דָּמוֹ", "שֶׁל", "עוֹלָם."] ∧
     (words.drop 17).take 9 = ["וְגָרְמָה", "לוֹ", "חַוָּה", "מִיתָה.", "לְפִיכָךְ", "מָסְרוּ", "מִצְוַת", "נִדָּה", "לָאִשָּׁה."]) ∧
    (roles1179.head? = some «adam» ∧ roles1179[1]? = some «eve» ∧ «adam» ≠ «eve») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFirstOfThreeExplanationsInShabbat
