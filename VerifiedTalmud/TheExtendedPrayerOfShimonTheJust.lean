import VerifiedTalmud.Catalog
/-! 5:2:6. The account reports alarm when the priest prolonged his prayer. Compare a rule without exception to a possible exception based on the object of prayer. In the reported identification with Shimon the Just, the speakers still reject prolongation despite his prayer for the Temple. -/
namespace Talmud.TheExtendedPrayerOfShimonTheJust
open Catalog

def words : List String := ["וְלֹא", "הָיָה", "מַאֲרִיךְ", "שֶׁלֹּא", "לְהַבְעִית", "אֶת", "יִשְׂרָאֵל.", "מַעֲשֶׁה", "בְאֶחָד", "שֶׁהֶאֱרִיךְ", "וְגָמְרוּ", "לְהִיכָּנֵס", "אַחֲרָיו.", "אָמְרוּ.", "שִׁמְעוֹן", "הַצַּדִּיק", "הָיָה.", "אָמְרוּ", "לוֹ.", "לָמָּה", "הֶאֱרַכְתָּה.", "אָמַר", "לָהֶן.", "מִתְפַּלֵּל", "הָיִיתִי", "עַל", "מִקְדַּשׁ", "אֱלֹהֵיכֶם", "שֶׁלֹּא", "יֵיחָרֵב.", "אָמְרוּ", "לוֹ.", "אַף", "עַל", "פִּי", "כֵן", "לֹא", "הָיִיתָ", "צָרִיךְ", "לְהַאֲרִיךְ."]

abbrev permits72 (exception templePrayer long : Bool) := !long || (exception && templePrayer)

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((words.drop 14).take 2 = ["שִׁמְעוֹן", "הַצַּדִּיק"]) else
  false

theorem textualCase (t l : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 0).take 7 = ["וְלֹא", "הָיָה", "מַאֲרִיךְ", "שֶׁלֹּא", "לְהַבְעִית", "אֶת", "יִשְׂרָאֵל."] ∧
     (words.drop 7).take 6 = ["מַעֲשֶׁה", "בְאֶחָד", "שֶׁהֶאֱרִיךְ", "וְגָמְרוּ", "לְהִיכָּנֵס", "אַחֲרָיו."]) ∧
    ((permits72 true t l ≠ permits72 false t l) ↔ t = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

theorem consequence  :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 14).take 3 = ["שִׁמְעוֹן", "הַצַּדִּיק", "הָיָה."] ∧
     (words.drop 23).take 7 = ["מִתְפַּלֵּל", "הָיִיתִי", "עַל", "מִקְדַּשׁ", "אֱלֹהֵיכֶם", "שֶׁלֹּא", "יֵיחָרֵב."] ∧
     (words.drop 32).take 8 = ["אַף", "עַל", "פִּי", "כֵן", "לֹא", "הָיִיתָ", "צָרִיךְ", "לְהַאֲרִיךְ."]) ∧
    (permits72 false true true = false ∧ permits72 true true true = true ∧ permits72 false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheExtendedPrayerOfShimonTheJust
