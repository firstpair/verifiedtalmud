import VerifiedTalmud.Catalog
/-! 5:3:3. Hold the marriage pending. Test only this ground for maintenance after the deadline, without treating its absence as a ruling against other grounds. Compare the bare deadline with the conjunction that also attributes the delay to him. A separate factual inquiry would classify a particular impediment. -/
namespace Talmud.JoshuaDelayAttribution
open Catalog

def words : List String := ["הִגִּיעַ", "זְמָן", "וְלֹא", "נִישְּׂאוּ", "אוֹכְלוֹת", "מִשֶּׁלּוֹ", "וְ[אֵינָם]", "אוֹכְלוֹת", "בַּתְּרוּמָה.", "מֵתוּ", "בַעֲלֵיהֶן", "אוֹכְלוֹת", "מִשֶּׁלּוֹ", "וְאוֹכְלוֹת", "בִּתְרוּמָה.", "אָמַר", "שְׁמוּאֵל", "אַחֲוֵי", "דְרִבִּי", "בְּרֶכְיָה.", "וְהוּא", "שֶׁשָּׁלֵם", "הַזְּמָן", "בַּרְבִיעִי.", "שֵׁשָּׁלֵם", "הַזְּמָן", "בַּשְּׁלִישִׁי", "בַּחֲמִישִׁי.", "רִבִּי", "חָמָא", "בַר", "עוּקְבָּא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה", "וְלֵוִי", "תְּרֵיהוֹן", "אָמְרִין.", "נַעֲשֶׂה", "כְמִי", "שֶׁחַבְּשׁוּהוּ", "סוֹפְרִים.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אִם", "הָיְתָה", "עִיכּוּבָהּ", "מַחְמָתוֹ", "נִיזּוֹנֶת", "מִשֶּׁלּוֹ."]

abbrev ground (due attributable : Bool) := due = true ∧ attributable = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 48).take 1 = ["לֵוִי."]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 34).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 4 = ["הִגִּיעַ", "זְמָן", "וְלֹא", "נִישְּׂאוּ"] ∧
     (words.drop 44).take 5 = ["אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."] ∧
     (words.drop 49).take 6 = ["אִם", "הָיְתָה", "עִיכּוּבָהּ", "מַחְמָתוֹ", "נִיזּוֹנֶת", "מִשֶּׁלּוֹ."]) ∧
    ((ground d true ∧ ¬ ground d false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d a : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 40).take 4 = ["נַעֲשֶׂה", "כְמִי", "שֶׁחַבְּשׁוּהוּ", "סוֹפְרִים."] ∧
     (words.drop 49).take 4 = ["אִם", "הָיְתָה", "עִיכּוּבָהּ", "מַחְמָתוֹ"]) ∧
    ((d = true ∧ ¬ ground d a) ↔ d = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.JoshuaDelayAttribution
