import VerifiedTalmud.Catalog
/-! 3:8:1–2. With no use for the sparks, an empty vessel is permitted. Adding water introduces the distinct concern of extinguishing. Keep water absent. In this comparison the collector wants the oil but has no use for the sparks. The distinction in use suffices to reverse the result. -/
namespace Talmud.OilAndSparksBeneathTheLamp
open Catalog

def paragraph1 : List String := ["משנה:", "נוֹתְנִין", "כֶּלִי", "תַחַת", "הַנֵּר", "לְקַבֵּל", "נִיצוֹצוֹת", "וְלֹא", "יִתֵּן", "לְתוֹכוֹ", "מַיִם", "מִפְּנֵי", "שֶׁהוּא", "מְכַבֶּה:"]
def paragraph2 : List String := ["הלכה:", "הָכָא", "אַתְּ", "אָמַר.", "אֵין", "נוֹתְנִין", "כֶּלִי", "תַּחַת", "הַנֵּר.", "לְקַבֵּל", "נִיצוֹצוֹת.", "וְלֹא", "יִתֵּן", "לְתוֹכוֹ", "מַיִם", "מִפְּנֵי", "שֶׁהוּא", "מְכַבֶּה.", "וְהָכָא", "אַתְּ", "אָמַר.", "נוֹתְנִין", "כֶּלִי", "תַחַת", "הַנֵּר.", "כָּאן", "שֶׁיֵּשׁ", "לוֹ", "צוֹרֶךְ", "בַּשֶּׁמֶן.", "וְכָאן", "אֵין", "לוֹ", "צוֹרֶךְ", "בַּנִּיצוֹצוֹת."]

def words : List String := paragraph1 ++ paragraph2
def place (needed water : Bool) := !needed && !water

theorem textualCase (w : Bool) :
    ((words.drop 1).take 10 = ["נוֹתְנִין", "כֶּלִי", "תַחַת", "הַנֵּר", "לְקַבֵּל", "נִיצוֹצוֹת", "וְלֹא", "יִתֵּן", "לְתוֹכוֹ", "מַיִם"]) ∧
    (place false w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n : Bool) :
    ((words.drop 39).take 10 = ["כָּאן", "שֶׁיֵּשׁ", "לוֹ", "צוֹרֶךְ", "בַּשֶּׁמֶן.", "וְכָאן", "אֵין", "לוֹ", "צוֹרֶךְ", "בַּנִּיצוֹצוֹת."]) ∧
    (place n false ≠ place false false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.OilAndSparksBeneathTheLamp
