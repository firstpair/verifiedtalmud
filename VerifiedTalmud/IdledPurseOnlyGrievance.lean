import VerifiedTalmud.Catalog
/-! 5:3:6–7. He may not sell the two lots together but one first and the other last, so the investor’s share is not mixed with his own. The first flag says he sells separately, the second that he bought the same kind for himself. One who leaves another’s money idle owes him only a grievance; one who leaves another’s field idle must compensate him. The first flag says the idled asset is a field, the second that it was idled. Rebbi Isaac of the Jerusalem Talmud is the catalog’s rabbi-yitzhak. -/
namespace Talmud.IdledPurseOnlyGrievance
open Catalog

def paragraph6 : List String := ["הַנּוֹתֵן", "מָעוֹת", "לַחֲבֵירוֹ", "לִיקַּח", "בָּהֶן", "פֵּירוֹת", "לְמַחֲצִית", "שָׂכָר", "רַשַּׁאי", "הַלּוֹקֵחַ", "לִיקַּח", "מֵאוֹתוֹ", "הַמִּין.", "כְּשֶׁמּוֹכֵר", "לֹא", "יִמְכּוֹר", "שְׁנַיִם", "כְּאַחַת", "אֶלָּא", "מוֹכֵר", "זֶה", "רִאשׁוֹן", "וְזֶה", "אַחֲרוֹן."]
def paragraph7 : List String := ["הַנּוֹתֵן", "מָעוֹת", "לַחֲבֵירוֹ", "לִיקַּח", "בָּהֶן", "פֵּירוֹת", "לְמַחֲצִית", "שָׂכָר", "רַשַּׁאי", "לִיקַּח", "מִכָּל", "מִין", "שֶׁיִּרְצֶה.", "לֹא", "יִקַּח", "לוֹ", "בָהֶן", "כְּסוּת", "וְעֵצִים.", "אָמַר", "רִבִּי", "יִצְחָק.", "הָדָא", "אָמְרָה.", "הַמְּבַטֵּל", "כִּיס", "חֲבֵירוֹ", "אֵין", "לוֹ", "עָלָיו", "אֶלָּא", "תִּרְעוֹמֶת.", "הַמְּבַטֵּל", "שְׂדֵה", "חֲבֵירוֹ", "חַיָיב", "לִשְׁפּוֹת", "לוֹ.", "הַמְּבַטֵּל", "סְפִינַת", "חֲבֵירוֹ", "וַחֲנוּת", "חֲבֵירוֹ", "מָהוּ."]

def words : List String := paragraph6 ++ paragraph7
abbrev mustCompensate (isField idled : Bool) : Bool := isField && idled
abbrev permittedSale (separately boughtSameKind : Bool) : Bool := separately || !boughtSameKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 43).take 3 = ["אָמַר", "רִבִּי", "יִצְחָק."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 13).take 5 = ["כְּשֶׁמּוֹכֵר", "לֹא", "יִמְכּוֹר", "שְׁנַיִם", "כְּאַחַת"]) ∧
    (permittedSale false true = false ∧ permittedSale true s = true ∧ permittedSale false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 48).take 7 = ["הַמְּבַטֵּל", "כִּיס", "חֲבֵירוֹ", "אֵין", "לוֹ", "עָלָיו", "אֶלָּא"]) ∧
    (mustCompensate false i = false ∧ mustCompensate true true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IdledPurseOnlyGrievance
