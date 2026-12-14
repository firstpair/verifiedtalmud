import VerifiedTalmud.Catalog
/-! 5:7:7. The Mishna sets every day for the idle and six months for sailors; those numbers are taken from it. Rabbi Yirmeya asks about the first; Rabbi Mana, who proposes the second, is not linked because two sages bear the name. From Shabbat eve to Shabbat eve, in refined language. -/
namespace Talmud.ScholarsAndTheWeeklyDuty
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בְּעָא.", "אִילֵּין", "תַּלְמִידֵי", "חֲכָמִים", "לֹא", "מִסְתַּבְּרָא", "מֵיעַבְּדִינוֹן", "בְּטֵילִין.", "אָמַר", "רִבִּי", "מָנָא.", "לֹא", "מִסְתַּבְּרָא", "דְלָא", "כְּאַסַּפּוֹן", "שֶׁהֵן", "יְגֵיעִין", "יוֹתֵר.", "רַב", "אָמַר.", "אוֹכֶלֶת", "עִמּוֹ", "מִּלֵּילֵי", "שֶׁבָּת", "לְלֵילֵי", "שַׁבָּת.", "בִּלְשׁוֹן", "נְקִיָיה."]

abbrev daysBetween (idle sailor : Bool) : Nat := if idle then 1 else if sailor then 180 else 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["רִבִּי", "יִרְמְיָה", "בְּעָא."]) else
  if p = «rav» then decide ((words.drop 20).take 3 = ["רַב", "אָמַר.", "אוֹכֶלֶת"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 7 = ["אִילֵּין", "תַּלְמִידֵי", "חֲכָמִים", "לֹא", "מִסְתַּבְּרָא", "מֵיעַבְּדִינוֹן", "בְּטֵילִין."] ∧
     (words.drop 13).take 7 = ["לֹא", "מִסְתַּבְּרָא", "דְלָא", "כְּאַסַּפּוֹן", "שֶׁהֵן", "יְגֵיעִין", "יוֹתֵר."]) ∧
    (daysBetween true false = 1 ∧ daysBetween false true = 180) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 6 = ["אוֹכֶלֶת", "עִמּוֹ", "מִּלֵּילֵי", "שֶׁבָּת", "לְלֵילֵי", "שַׁבָּת."]) ∧
    (daysBetween false false = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScholarsAndTheWeeklyDuty
