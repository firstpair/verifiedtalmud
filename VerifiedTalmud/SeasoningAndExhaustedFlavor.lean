import VerifiedTalmud.Catalog
/-! 11:1:2–3. For the flavoring use described here, pressing for juice separates the two cases. Ordinary spices require exhaustion of flavor in the transfer example. Dill is disregarded upon flavoring the dish under the rabbinic rule. -/
namespace Talmud.SeasoningAndExhaustedFlavor
open Catalog

def paragraph2 : List String := ["הלכה:", "אֵין", "נוֹתְנִין", "דְּבֵילָה", "וּגְרוֹגְרוֹת", "לְתוֹךְ", "הַמּוּרִיֵּיס", "כו׳.", "תַּנֵּי", "נוֹתֵן", "דְּבֵילָה", "וּגְרוֹגְרוֹת", "לְתוֹךְ", "הַמּוּרִיֵּיס", "כְּדֶרֶךְ", "שֶׁנּוֹתֵן", "תַּבְלִין", "וּבִלְבָד", "שֶׁלֹּא", "יִסְחֲטֵם", "לְהוֹצִיא", "מֵימֵיהֶם.", "וּבְתַבְלִין", "מוּתָּר", "שֶׁכָּךְ", "הוּא", "מְלָאכְתָן.", "צְרוֹר", "תַּבְלִין", "שֶׁנְּתָנוֹ", "לְתוֹךְ", "קְדֵירָה", "זוֹ", "וְחָזַר", "וּנְתָנוֹ", "לְתוֹךְ", "קְדֵירָה", "אֲחֶרֶת", "אִם", "בָּטֵל", "טַעֲמוֹ", "מוּתָּר", "וְאִם", "לָאו", "אָסוּר."]
def paragraph3 : List String := ["מַה", "בֵּינָהּ", "לְבֵין", "שֶׁבֶת.", "לֹא", "כֵן", "תַּנֵּי", "הַשֶּׁבֶת", "שֶׁנָּתַן", "טַעַם", "בִּקְדֵירָה", "אֵין", "בָּהּ", "מִשּׁוּם", "תְּרוּמָה.", "וְאֵינָהּ", "מְטַמְּאָה", "טוּמְאַת", "אוֹכְלִין.", "מִשֶּׁלָּךְ", "נָתְנוּ", "לָךְ", "בְּדִין", "הָיָה", "שֶׁלֹּא", "תְּטַמֵּא", "טוּמְאַת", "אוֹכְלִין", "וְהֵן", "אָמְרוּ", "שֶׁתְּטַמֵּא", "טוּמְאַת", "אוֹכְלִין.", "וְהֵן", "אָמְרוּ", "מִכֵּיוָן", "שֶׁנָּתְנָה", "טַעַם", "בִּקְדֵירָה", "בָּטְלָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev use444 (spice squeezed : Bool) := spice || !squeezed
abbrev released444 (dill gaveTaste exhausted : Bool) := if dill then gaveTaste else exhausted

theorem textualCase (s : Bool) :
    ((words.drop 17).take 10 = ["וּבִלְבָד", "שֶׁלֹּא", "יִסְחֲטֵם", "לְהוֹצִיא", "מֵימֵיהֶם.", "וּבְתַבְלִין", "מוּתָּר", "שֶׁכָּךְ", "הוּא", "מְלָאכְתָן."]) ∧
    (use444 true s ≠ use444 false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Bool) :
    ((words.drop 38).take 7 = ["אִם", "בָּטֵל", "טַעֲמוֹ", "מוּתָּר", "וְאִם", "לָאו", "אָסוּר."] ∧
     (words.drop 80).take 5 = ["מִכֵּיוָן", "שֶׁנָּתְנָה", "טַעַם", "בִּקְדֵירָה", "בָּטְלָה."]) ∧
    (released444 true true e ≠ released444 false true e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SeasoningAndExhaustedFlavor
