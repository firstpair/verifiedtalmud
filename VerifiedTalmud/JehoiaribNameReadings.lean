import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:5:11. Number the two explanations in order of appearance. Rabbi Levi gives the name with its town. Rabbi Berekhya reads the names as sentences about quarrel and exile. The model records only that the explanations are distinct. -/
namespace Talmud.JehoiaribNameReadings
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לְוִי.", "יְהוֹיָרִיב", "גַּבְרָה", "מֵירוֹן", "קַרְתָּה.", "מְסַרְבֵיי.", "מְסַר", "בֵּיְיתָא", "לִשׂנָאַיָיא.", "אָמַר", "רִבִּי", "בֶּרֶכְיָה.", "[יְהוֹיָרִיב]", "י״ה", "הֵרִיב", "עִם", "בָּנָיו", "עַל", "שֶׁמָּרוּ", "וְסָרְבוּ", "בוֹ", "יְדַעְיָה", "עָמוֹק", "צִיפּוֹרִים.", "יְדַע", "יָ״ה", "עֵיצָה", "עֲמוּקָה", "שֶׁבְּלִיבָּם", "וְהֶגְלָם", "לְצִיפּוֹרִין."]

abbrev reading (p : Person) : Option Nat := if p = «rabbi-levi» then some 0 else if p = «rabbi-berekhyah» then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 2).take 1 = ["לְוִי."]) else
  if p = «rabbi-berekhyah» then decide ((words.drop 13).take 1 = ["בֶּרֶכְיָה."]) else
  false


def participant (p : Person) : Bool :=
  if p = «yehoyariv» then decide ((words.drop 3).take 2 = ["יְהוֹיָרִיב", "גַּבְרָה"]) else
  if p = «watch-of-jedaiah» then decide ((words.drop 23).take 2 = ["יְדַעְיָה", "עָמוֹק"]) else
  false

theorem textualCase  :
    (participant «yehoyariv» = true ∧
     participant «watch-of-jedaiah» = true) ∧
    ((inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-berekhyah» = true ∧
     (words.drop 0).take 7 = ["אָמַר", "רִבִּי", "לְוִי.", "יְהוֹיָרִיב", "גַּבְרָה", "מֵירוֹן", "קַרְתָּה."]) ∧
    (reading «rabbi-levi» = some 0 ∧ reading «rabbi-berekhyah» = some 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «yehoyariv» = true ∧
     participant «watch-of-jedaiah» = true) ∧
    ((inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-berekhyah» = true ∧
     (words.drop 11).take 3 = ["אָמַר", "רִבִּי", "בֶּרֶכְיָה."] ∧
     (words.drop 26).take 7 = ["יְדַע", "יָ״ה", "עֵיצָה", "עֲמוּקָה", "שֶׁבְּלִיבָּם", "וְהֶגְלָם", "לְצִיפּוֹרִין."]) ∧
    (reading «rabbi-levi» ≠ reading «rabbi-berekhyah»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JehoiaribNameReadings
