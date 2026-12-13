import VerifiedTalmud.Catalog
/-! 5:1:5. Assume the worker made the trip. The specific errand pays for travel even where nothing was brought back. Among the two arrangements, only an unsuccessful trip lets the obligation distinguish the terms. The application to mixed work remains a question. -/
namespace Talmud.SpecifiedErrandWages
open Catalog

def words : List String := ["הָיָה", "עוֹשֶׂה", "עִמּוֹ", "חֲצִי", "יוֹם", "בְּאִיסּוּר", "חֲצִי", "יוֹם", "בְּהֵיתֵר.", "הָיָה", "מוֹכֵר", "חוּלִין", "וְשֵׁינִי", "בְּכֶרֶֶךְ", "אֶחָד", "אֵי", "זֶה", "שֶׁיִּרְצֶה", "חוּלִין", "יַעֲשֶׂה.", "וְשֵׁינִי", "יַעֲשֶׂה.", "וְהָכָא", "כֵן.", "נִישְׁמְּעִינָהּ", "מִן", "הָדָא.", "הַשּׂוֹכֵר", "אֶת", "הַפּוֹעֵל", "לְהָבִיא", "יַיִן", "לַחוֹלֶה.", "אִם", "הֵבִיא", "לוֹ", "חַיָיב", "לִיתֵּן", "לוֹ.", "וְאִם", "לָאו", "אֵין", "חַיָיב", "לִיתֵּן", "לוֹ.", "אֲבָל", "אִם", "אָמַר", "לוֹ.", "יַיִן", "לַחוֹלֶה", "מִמָּקוֹם", "פְּלוֹנִי", "וְתַפּוּחַ", "לַחוֹלֶה", "מִמָּקוֹם", "פְּלוֹנִי.", "בֵּין", "הֵבִיא", "בֵין", "לֹא", "הֵבִיא", "חַיָיב", "לִיתֵּן", "לוֹ.", "דְּמֵי", "רַגְלָיו", "נוֹתֵן", "לוֹ.", "וָכָא", "לֹא", "דְמֵי", "רַגְלָיו", "נוֹתֵן", "לוֹ."]

abbrev owed (specified delivered : Bool) := specified = true ∨ delivered = true

theorem textualCase (d : Bool) :
    ((words.drop 33).take 6 = ["אִם", "הֵבִיא", "לוֹ", "חַיָיב", "לִיתֵּן", "לוֹ."] ∧
     (words.drop 57).take 8 = ["בֵּין", "הֵבִיא", "בֵין", "לֹא", "הֵבִיא", "חַיָיב", "לִיתֵּן", "לוֹ."]) ∧
    ((owed true d ∧ ¬ owed false d) ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 49).take 4 = ["יַיִן", "לַחוֹלֶה", "מִמָּקוֹם", "פְּלוֹנִי"] ∧
     (words.drop 65).take 4 = ["דְּמֵי", "רַגְלָיו", "נוֹתֵן", "לוֹ."]) ∧
    ((∀ a b : Bool, (owed a d ↔ owed b d) → a = b) ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SpecifiedErrandWages
