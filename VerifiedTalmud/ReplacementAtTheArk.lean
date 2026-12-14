import VerifiedTalmud.Catalog
/-! 5:3:11. The flags record that the replacement begins where the first reader stopped and that this point counts as the start of a blessing. The reader who fell silent, Batitay, has no catalog entry. The same flags. Since the congregation had answered the sanctification, the stopping point is like the start of a blessing. -/
namespace Talmud.ReplacementAtTheArk
open Catalog

def words : List String := ["בְּטִיטַיי", "אִישְׁתַּתַּק", "בְּאוֹפָנַיָיה", "אֲתוּן", "וְשַׁיְילוּן", "לְרִבִּי", "אָבוּן.", "אֲמַר", "לוֹן", "רִבִּי", "אָבוּן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "זֶה", "שֶׁעוֹבֵר", "תַּחְתָּיו", "יַתְחִיל", "מִמָּקוֹם", "שֶׁפָּסַק.", "אָ‍מְרִין", "לֵיהּ", "וְהָא", "תַנִּינָן", "מַתְחִיל", "הַבְּרָכָה", "שֶׁטָּעָה", "זֶה.", "אֲמַר", "לוֹן", "מִכֵּיוָן", "דַּעֲנִיתוּן", "קְדוּשְׁתָּא", "כְּמִי", "שֶׁהוּא", "תְּחִילַת", "בְּרָכָה."]

abbrev agreesWithMishna (startsWhereHeStopped stopIsStartOfBlessing : Bool) := !startsWhereHeStopped || stopIsStartOfBlessing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 9).take 3 = ["רִבִּי", "אָבוּן", "בְּשֵׁם"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 12).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 16).take 6 = ["זֶה", "שֶׁעוֹבֵר", "תַּחְתָּיו", "יַתְחִיל", "מִמָּקוֹם", "שֶׁפָּסַק."]) ∧
    (agreesWithMishna true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 32).take 7 = ["מִכֵּיוָן", "דַּעֲנִיתוּן", "קְדוּשְׁתָּא", "כְּמִי", "שֶׁהוּא", "תְּחִילַת", "בְּרָכָה."]) ∧
    (agreesWithMishna false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ReplacementAtTheArk
