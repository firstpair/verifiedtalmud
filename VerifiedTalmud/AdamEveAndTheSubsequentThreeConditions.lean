import VerifiedTalmud.Catalog
/-! 9:1:9. The answer to the students presents these as the two initial cases. Possible means passing these three necessary conditions alone. Presence denotes the Shekhinah. -/
namespace Talmud.AdamEveAndTheSubsequentThreeConditions
open Catalog

def words : List String := ["חָזְרוּ", "וְשָׁאֲלוּ", "אוֹתוֹ.", "מַה", "אָהֵן", "דִּכְתִיב", "נַעֲשֵׂה", "אָדָם", "בְּצַלְמֵינוּ", "כִּדְמוּתֵינוּ.", "אָמַר", "לָהֶן", "וַיִּבְרְאוּ", "אֱלֹהִים", "אֶת", "הָאָדָם", "בְּצַלְמָם", "אֵין", "כְּתִיב", "כָּאן", "אֶלָּא", "וַיִּבְרָא", "אֱלֹהִים", "אֶת", "הָאָדָם", "בְּצַלְמוֹ.", "אָמְרוּ", "לוֹ", "תַלְמִידָיו", "לְאֶילּוּ", "דָּחִיתָה", "בְּקָנֶה", "לָנוּ", "מַה", "אַתָּה", "מֵשִיב.", "אָמַר", "לָהֶן", "לְשֶׁעָבַר", "אָדָם", "נִבְרָא", "מִן", "הֶעָפָר", "וְחַוָּה", "נִבְרָאת", "מִן", "הָאָדָם.", "מֵאָדָם", "וָאֵילַךְ", "בְּצַלְמֵינוּ", "כִּדְמוּתֵינוּ.", "אִי", "אֶיפְשַׁר", "לָאִישׁ", "בְּלֹא", "אִשָּׁה.", "וְאִי", "אֶפְשַׁר", "לְאִשָּׁה", "בְּלֹא", "אִישׁ.", "אִי", "אֶיפְשַׁר", "לִשְׁנֵיהֶן", "בְּלֹא", "שְׁכִינָה."]

inductive Origin where | dust | adam deriving DecidableEq
abbrev origin (eve : Bool) := if eve then Origin.adam else Origin.dust
abbrev possible (man woman presence : Bool) := man && woman && presence

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 39).take 2 = ["אָדָם", "נִבְרָא"]) else
  if p = «eve» then decide ((words.drop 43).take 1 = ["וְחַוָּה"]) else
  false

theorem textualCase  :
    (inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     (words.drop 39).take 8 = ["אָדָם", "נִבְרָא", "מִן", "הֶעָפָר", "וְחַוָּה", "נִבְרָאת", "מִן", "הָאָדָם."]) ∧
    (origin false = .dust ∧ origin true = .adam) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m w p : Bool) :
    (inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     (words.drop 51).take 15 = ["אִי", "אֶיפְשַׁר", "לָאִישׁ", "בְּלֹא", "אִשָּׁה.", "וְאִי", "אֶפְשַׁר", "לְאִשָּׁה", "בְּלֹא", "אִישׁ.", "אִי", "אֶיפְשַׁר", "לִשְׁנֵיהֶן", "בְּלֹא", "שְׁכִינָה."]) ∧
    (possible m w p = false ↔ m = false ∨ w = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> cases p <;> decide

end Talmud.AdamEveAndTheSubsequentThreeConditions
