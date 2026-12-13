import VerifiedTalmud.Catalog
/-! 2:3:6. Assuming the suggested alignment with Rabbi Elazar, his permission determines both sides of the anonymous disagreement and assigns prohibition to Rabbi Yehoshua ben Levi. Reversing both speakers keeps the opposition intact but cannot preserve the suggested agreement with the same third teacher. -/
namespace Talmud.WhichTeacherPermitsSleep
open Catalog

def words : List String := ["(רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "אִמִּי", "בְשֵׁם", "רִבִּי", "לָעְזָר.)", "בַּר", "נְטוֹזָא", "אִיתְגַּלְיָין", "לֵיהּ", "גִּיגִּיתֵיהּ.", "שְׁאִיל", "לְרִבִּי", "בָּא", "בַּר", "מָמָל.", "אָמַר", "לֵיהּ.", "אִם", "הָיָה", "נִכְנָס", "וְיוֹצֵא", "מוּתָּר.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "אִמִּי", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "אִם", "הָיָה", "יָשֵׁן", "מוּתָּר.", "רִבִּי", "חֲנִינָה", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "חַד", "אָמַר.", "יָשֵׁן", "מוּתָּר.", "וְחַד", "אָמַר.", "יָשֵׁן", "אָסוּר.", "מִסְתַּבְּרָא", "דְרִבִּי", "חֲנִינָה", "אָמַר.", "יָשֵׁן", "מוּתָּר.", "דִּבְכָל", "אֲתַר", "סָמִיךְ", "רִבִּי", "לָעְזָר", "לְרִבִּי", "חֲנִינָה."]

def fits (hanina levi elazar : Bool) := (hanina != levi) && (hanina == elazar)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 41).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 33).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (h l : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 45).take 8 = ["חַד", "אָמַר.", "יָשֵׁן", "מוּתָּר.", "וְחַד", "אָמַר.", "יָשֵׁן", "אָסוּר."] ∧
     (words.drop 53).take 6 = ["מִסְתַּבְּרָא", "דְרִבִּי", "חֲנִינָה", "אָמַר.", "יָשֵׁן", "מוּתָּר."]) ∧
    (fits h l true = true ↔ h = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (h l e : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 59).take 7 = ["דִּבְכָל", "אֲתַר", "סָמִיךְ", "רִבִּי", "לָעְזָר", "לְרִבִּי", "חֲנִינָה."]) ∧
    (fits h l e = true → fits (!h) (!l) e = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> cases e <;> decide

end Talmud.WhichTeacherPermitsSleep
