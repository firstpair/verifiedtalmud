import VerifiedTalmud.Catalog
/-! 5:2:1. Fix the vow against one partner. True selects Eliezer ben Yaakov’s reading. Leave the numbered namesake unresolved. Only the defense stated in the mishna is tested. -/
namespace Talmud.OutsiderInThePartnersCourtyard
open Catalog

def words : List String := ["משנה:", "הָיָה", "אֶחָד", "מִן", "הַשּׁוּק", "מוּדָּר", "מֵאֶחָד", "מֵהֶן", "הֲנָיָיה", "לֹא", "יִכָּנֵס", "לֶחָצֵר.", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "יָכוֹל", "הוּא", "לוֹמַר", "לוֹ", "בְּתוֹךְ", "שֶׁלַּחֲבֵירָךְ", "אֲנִי", "נִכְנָס", "וְאֵינִי", "נִכְנָס", "לְתוֹךְ", "שֶׁלָּךְ."]

abbrev entry (jacobView partnerOnly : Bool) := jacobView && partnerOnly

theorem textualCase (j p : Bool) :
    ((words.drop 1).take 11 = ["הָיָה", "אֶחָד", "מִן", "הַשּׁוּק", "מוּדָּר", "מֵאֶחָד", "מֵהֶן", "הֲנָיָיה", "לֹא", "יִכָּנֵס", "לֶחָצֵר."] ∧
     (words.drop 12).take 13 = ["רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "יָכוֹל", "הוּא", "לוֹמַר", "לוֹ", "בְּתוֹךְ", "שֶׁלַּחֲבֵירָךְ", "אֲנִי", "נִכְנָס"]) ∧
    (entry j p = true ↔ j = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases p <;> decide

theorem consequence (j : Bool) :
    ((words.drop 21).take 8 = ["בְּתוֹךְ", "שֶׁלַּחֲבֵירָךְ", "אֲנִי", "נִכְנָס", "וְאֵינִי", "נִכְנָס", "לְתוֹךְ", "שֶׁלָּךְ."]) ∧
    (entry j false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.OutsiderInThePartnersCourtyard
