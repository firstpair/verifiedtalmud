import VerifiedTalmud.Catalog
/-! 1:6:9. The Sarah question receives a scope objection. Distinguish the original addressee from a universal extension which would need another premise. The second reply explicitly retains the first name. Adding a new one is compatible with continuing to use the earlier one. -/
namespace Talmud.TwoRepliesToTheRenamingAnalogy
open Catalog

def words : List String := ["וְדִכְוָתָהּ", "הַקּוֹרֵא", "לְשָׂרָה", "שָׂרַי", "עוֹבֵר", "בַּעֲשֵׂה.", "הוּא", "נִצְטַוָּה", "עָלֶיהָ.", "וְדִכְוָותָהּ", "הַקּוֹרֵא", "לְיִשְׂרָאֵל", "יַעֲקֹב", "עוֹבֵר", "בַּעֲשֵׂה.", "שֵׁינִי", "נִיתְוַסֵּף", "לוֹ", "הָרִאשׁוֹן", "לֹא", "נֶעֱקַר", "מִמֶּנּוּ."]

abbrev addressed70 (originalAddressee universal : Bool) := originalAddressee || universal
abbrev retained70 (added removed : Bool) := added && !removed

def inPassage (p : Person) : Bool :=
  if p = «sarah» then decide ((words.drop 2).take 1 = ["לְשָׂרָה"]) else
  if p = «jacob» then decide ((words.drop 12).take 1 = ["יַעֲקֹב"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «sarah» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 1).take 8 = ["הַקּוֹרֵא", "לְשָׂרָה", "שָׂרַי", "עוֹבֵר", "בַּעֲשֵׂה.", "הוּא", "נִצְטַוָּה", "עָלֶיהָ."]) ∧
    (addressed70 false u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «sarah» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 10).take 5 = ["הַקּוֹרֵא", "לְיִשְׂרָאֵל", "יַעֲקֹב", "עוֹבֵר", "בַּעֲשֵׂה."] ∧
     (words.drop 15).take 7 = ["שֵׁינִי", "נִיתְוַסֵּף", "לוֹ", "הָרִאשׁוֹן", "לֹא", "נֶעֱקַר", "מִמֶּנּוּ."]) ∧
    (retained70 true false = true ∧ retained70 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRepliesToTheRenamingAnalogy
