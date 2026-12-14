import VerifiedTalmud.Catalog
/-! 2:6:2. Neither one blessing nor three were said. The function returns the number of blessings after eating: three only for an olive’s size of bread. The rule linking three blessings after with “Who brings forth bread” before was stated to exclude other kinds; bread less than an olive still needs the blessing before. -/
namespace Talmud.OliveSizeAndTheBreadBlessing
open Catalog

def words : List String := ["הלכה:", "הֲוִינָן", "סָבְרִין", "מֵימַר.", "שֶׁלֹּא", "בֵירַךְ", "אַחֲרָיו", "שָׁלֹשׁ", "בְּרָכוֹת.", "הָא", "בְרָכָה", "אַחַת", "בֵּירַךְ.", "אַשְׁכַּח", "תַּנֵּי.", "לֹא", "בְרָכָה", "אַחַת", "וְלֹא", "שָׁלֹשׁ", "בְּרָכוֹת.", "תַּנֵּי.", "כָּל", "שֶׁאוֹמְרִין", "עָלָיו", "שָׁלֹשׁ", "בְּרָכוֹת", "אוֹמְרִים", "לְפָנָיו.", "הַמּוֹצִיא", "לֶחֶם", "מִן", "הָאָרֶץ.", "כָּל", "שֶׁאֵין", "אוֹמְרִין", "אַחֲרָיו", "שָׁלֹשׁ", "בְּרָכוֹת", "אֵין", "אוֹמְרִים", "לְפָנָיו.", "הַמּוֹצִיא", "לֶחֶם", "מִן", "הָאָרֶץ.", "הָתִיבוֹן.", "הֲרֵי", "פָחוּת", "מִכְּזַיִת", "אֵין", "אוֹמְרִין", "עָלָיו", "שָׁלֹשׁ", "בְּרָכוֹת.", "מֵעַתָּה", "לֹא", "יֹאמְרוּ", "לְפָנָיו.", "הַמּוֹצִיא", "לֶחֶם", "מִן", "הָאָרֶץ.", "רִבִּי", "יַעֲקֹב", "בַּא", "אָחָא", "אָמַר.", "לְשְׁאָר", "הַמִּינִין", "נִצְרְכָה."]

abbrev blessingAfter (oliveSize bread : Bool) : Nat := if bread && oliveSize then 3 else 0
abbrev hamotziBefore (bread : Bool) : Bool := bread

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 63).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּא", "אָחָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 15).take 5 = ["לֹא", "בְרָכָה", "אַחַת", "וְלֹא", "שָׁלֹשׁ"]) ∧
    (blessingAfter true true = 3 ∧ blessingAfter false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 66).take 4 = ["אָחָא", "אָמַר.", "לְשְׁאָר", "הַמִּינִין"]) ∧
    (hamotziBefore true = true ∧ blessingAfter o false = 0) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OliveSizeAndTheBreadBlessing
