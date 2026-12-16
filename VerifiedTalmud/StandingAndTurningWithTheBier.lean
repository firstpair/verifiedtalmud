import VerifiedTalmud.Catalog
/-! 9:3:6. The cited square court has six cubits on each side. Its area in square cubits applies to the stationary case. The discussion includes bearers and two successive relief groups. With room for the first two, clearance for the third still matters. No turning radius is specified. -/
namespace Talmud.StandingAndTurningWithTheBier
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "וְעוֹשֶׂה", "חָצֵר", "עַל", "פֶּתַח", "הַמְעָרָה", "שֵׁשׁ", "עַל", "שֵׁשׁ", "כִּמְלוֹא", "הַמִּיטָּה.", "וְהָכָא", "הוּא", "אָמַר", "הָכֵין.", "תַּמָּן", "מְלֹא", "הַמִּיטָּה", "עוֹמֶדֶת.", "בְּרַם", "הָכָא", "מְלוֹא", "מִיטָּה", "חוֹזֶרֶת.", "עַד", "אֵיכָן.", "עַד", "כְּדֵי", "נוֹשְׂאֵי", "הַמִּיטָּה", "וְחִילּוּפֵיהֶן", "וְחִילּוּפֵי", "חִילּוּפֵיהֶן."]

abbrev turning405 (bearers relief second : Bool) := bearers && relief && second

theorem textualCase  :
    ((words.drop 7).take 5 = ["שֵׁשׁ", "עַל", "שֵׁשׁ", "כִּמְלוֹא", "הַמִּיטָּה."] ∧
     (words.drop 16).take 4 = ["תַּמָּן", "מְלֹא", "הַמִּיטָּה", "עוֹמֶדֶת."]) ∧
    (words[7]? = some "שֵׁשׁ" ∧ words[9]? = words[7]? ∧ 6*6 = 36) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 20).take 5 = ["בְּרַם", "הָכָא", "מְלוֹא", "מִיטָּה", "חוֹזֶרֶת."] ∧
     (words.drop 29).take 5 = ["נוֹשְׂאֵי", "הַמִּיטָּה", "וְחִילּוּפֵיהֶן", "וְחִילּוּפֵי", "חִילּוּפֵיהֶן."]) ∧
    (turning405 true true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StandingAndTurningWithTheBier
