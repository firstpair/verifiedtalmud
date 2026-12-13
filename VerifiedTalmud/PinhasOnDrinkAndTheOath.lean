import VerifiedTalmud.Catalog
/-! 2:1:5. In Rabbi Pinḥas’s inference, liability for drinking can distinguish the two readings of “eat” only when the drink is fit and the oath did not mention drinking separately. Exemption for an unfit drink combined with liability for a fit one determines only that drinking was covered somehow. Either explicit wording or broad construction can supply that coverage. -/
namespace Talmud.PinhasOnDrinkAndTheOath
open Catalog

def words : List String := ["רִבִּי", "חֲנַנְיָה", "בְּשֵׁם", "רִבִּי", "פִּינְחָס", "שָׁמַע", "לָהּ", "מִן", "הָכָא.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "וְאָכַל", "אוֹכְלִין", "שֶׁאֵינָן", "רְאוּיִין", "לָאֲכִילָה", "וְשָׁתָה", "מַשְׁקִין", "שֶׁאֵינָן", "רְאוּיִין", "לִשְׁתִיָיה", "פָּטוּר.", "הָא", "אִם", "שָׁתָה", "מַשְׁקִין", "שֶׁרְאוּיִין", "לִשְׁתִיָיה", "חַיָיב.", "לֹא", "בִשְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "נִיחָא.", "בְּמַתְנִיתָא", "דְּנָן", "מָרִין", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "בְּרַם", "כְּרַבָּנִין", "דְּאִינּוּן", "מָרִין", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "וְשֶׁלֹּא", "אֶשְׁתֶּה."]

def liability (wordDrink includesDrink fit : Bool) := (wordDrink || includesDrink) && fit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 3).take 2 = ["רִבִּי", "פִּינְחָס"]) else
  false

theorem textualCase (w f : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 23).take 7 = ["הָא", "אִם", "שָׁתָה", "מַשְׁקִין", "שֶׁרְאוּיִין", "לִשְׁתִיָיה", "חַיָיב."] ∧
     (words.drop 45).take 5 = ["שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "וְשֶׁלֹּא", "אֶשְׁתֶּה."]) ∧
    (liability w true f ≠ liability w false f ↔ w = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

theorem consequence (w i : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 17).take 6 = ["וְשָׁתָה", "מַשְׁקִין", "שֶׁאֵינָן", "רְאוּיִין", "לִשְׁתִיָיה", "פָּטוּר."] ∧
     (words.drop 41).take 2 = ["בְּרַם", "כְּרַבָּנִין"]) ∧
    ((liability w i false = false ∧ liability w i true = true) ↔ w = true ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.PinhasOnDrinkAndTheOath
