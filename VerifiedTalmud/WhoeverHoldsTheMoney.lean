import VerifiedTalmud.Catalog
/-! 4:2:1. The first flag marks that the buyer pulled the produce, the second that he paid. Once the produce is pulled, there is no retracting. Payment without pulling does not acquire, so retraction is possible. Rabbi Shimon of the Mishnah (taken as shimon-bar-yochai) holds that whoever holds the money has the upper hand. -/
namespace Talmud.WhoeverHoldsTheMoney
open Catalog

def words : List String := ["משנה:", "כֵּיצַד", "מָשַׁךְ", "מִמֶּנּוּ", "פֵּירוֹת", "וְלֹא", "נָתַן", "לוֹ", "מָעוֹת", "אֵינוֹ", "יָכוֹל", "לַחֲזוֹר", "נָתַן", "לוֹ", "מָעוֹת", "וְלֹא", "מָשַׁךְ", "לוֹ", "פֵירוֹת", "יָכוֹל", "לַחֲזוֹר", "בּוֹ.", "אֲבָל", "אָמְרוּ", "מִי", "שֶׁפָּרַע", "מֵאַנְשֵׁי", "דוֹר", "הַמַּבּוּל", "עָתִיד", "לְהִיפָּרַע", "מִמִּי", "שֶׁאֵינוֹ", "עוֹמֵד", "בְּדִבּוּרוֹ.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "כָּל", "שֶׁהַכֶּסֶף", "בְּיָדוֹ", "יָדוֹ", "עַל", "הָעֶלְיוֹנָה."]

abbrev canRetract (pulledProduce paidMoney : Bool) : Bool := !pulledProduce

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 1 = ["שִׁמְעוֹן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 10 = ["מָשַׁךְ", "מִמֶּנּוּ", "פֵּירוֹת", "וְלֹא", "נָתַן", "לוֹ", "מָעוֹת", "אֵינוֹ", "יָכוֹל", "לַחֲזוֹר"]) ∧
    (canRetract true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 9 = ["נָתַן", "לוֹ", "מָעוֹת", "וְלֹא", "מָשַׁךְ", "לוֹ", "פֵירוֹת", "יָכוֹל", "לַחֲזוֹר"]) ∧
    (canRetract false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhoeverHoldsTheMoney
