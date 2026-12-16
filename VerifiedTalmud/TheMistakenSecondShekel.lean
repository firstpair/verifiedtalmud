import VerifiedTalmud.Catalog
/-! 2:3:3. In the absence of any debt the mistaken designation fails. The collective reading below concerns only the second coin when one is owed. Compare the individual mistake with the collective “these” hypothesis. The bracketed Hebrew develops the gift analogy more fully than the aligned English question. Keep the result conditional. -/
namespace Talmud.TheMistakenSecondShekel
open Catalog

def words : List String := ["הַמַּפְרִישׁ", "שִׁקְלוֹ", "וְסָבוּר", "שֶׁהוּא", "חַיָיב", "וְנִמְצָא", "שֶׁאֵינוֹ", "חַיָיב.", "לֹא", "קָדַשׁ.", "הַמַּפְרִישׁ", "שְׁנַיִם", "וְסָבוּר", "שֶׁהוּא", "חַיָיב", "שְׁנַיִם", "וְנִמְצָא", "שֶׁאֵינוֹ", "חַיָיב", "אֶלָּא", "אֶחָד.", "אוֹתוֹ", "הַשֵּׁינִי", "מָה", "אַתְּ", "עֲבַד", "לֵיהּ.", "[נִשְׁמְעִינָהּ", "מִן", "הָדָא.", "הִפְרִישׁ", "חַטָּאתוֹ]", "סָבוּר", "שֶׁהוּא", "חַיָיב", "וְנִמְצָא", "שֶׁאֵינוֹ", "חַיָיב.", "לֹא", "קָדְשָׁה.", "הִפְרִישׁ", "שְׁתַּיִם", "וְסָבוּר", "שֶׁהוּא", "חַיָיב", "שְׁתַּיִם", "וְנִמְצָא", "שֶׁאֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "אוֹתָהּ", "הַשְּׁנִיָיה", "מָה", "אַתְּ", "עֲבַד", "לָהּ.", "(בָּאוֹמֵר)", "[אֶלָּא", "רוֹעָה.", "הָכָא", "נַמֵּי", "אֵלּוּ", "לִנְדָבָה.", "הֵיאַךְ", "אַתָּה", "אוֹמֵר]", "אֵילּוּ."]

inductive Outcome1193 where
  | ordinary | payment | gift
  deriving DecidableEq
open Outcome1193
abbrev status1193 (owesTwo owesOne collective : Bool) := if owesTwo then payment else if owesOne && collective then gift else ordinary

theorem textualCase (c : Bool) :
    ((words.drop 0).take 10 = ["הַמַּפְרִישׁ", "שִׁקְלוֹ", "וְסָבוּר", "שֶׁהוּא", "חַיָיב", "וְנִמְצָא", "שֶׁאֵינוֹ", "חַיָיב.", "לֹא", "קָדַשׁ."]) ∧
    (status1193 false false c = ordinary) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 10).take 11 = ["הַמַּפְרִישׁ", "שְׁנַיִם", "וְסָבוּר", "שֶׁהוּא", "חַיָיב", "שְׁנַיִם", "וְנִמְצָא", "שֶׁאֵינוֹ", "חַיָיב", "אֶלָּא", "אֶחָד."] ∧
     (words.drop 60).take 4 = ["הָכָא", "נַמֵּי", "אֵלּוּ", "לִנְדָבָה."]) ∧
    (status1193 false true c = gift ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheMistakenSecondShekel
