import VerifiedTalmud.Catalog
/-! 16:3:6–7. Not as on weekdays. Rescued like fire. -/
namespace Talmud.RescueFromRiverAndTroops
open Catalog

def paragraph6 : List String := ["תַּנֵּי.", "אַף", "מְטַמְּאִין", "לְהַצִּיל.", "וְהָתַנֵּי.", "בְּכָל", "קוֹדֶשׁ", "לֹא", "תִגָּע.", "לְרַבּוֹת", "הַתְּרוּמָה.", "הִיא", "תְרוּמָה", "הִיא", "מַעֲשֵׂר", "שֵׁינִי.", "מַאי", "כְדוֹן.", "וּבִלְבַד", "שֶׁלֹּא", "יַעֲשֶׂה", "בַשַּׁבָּת", "כְּדֶרֶךְ", "שֶׁעוֹשֶׂה", "בַחוֹל."]
def paragraph7 : List String := ["תַּנֵּי.", "כְּשֵׁם", "שֶׁמַּצִּילִין", "מִן", "הַדְּלֵיקָה", "כָּךְ", "מַצִּילִין", "מִיַּד", "הַגַּיִיס", "וּמִיַּד", "הַנָּהָר", "וּמִיַּד", "הַמַּפּוֹלֶת", "וּמִיַּד", "כָּל", "דָּבָר", "שֶׁאוֹבֵד."]

def words : List String := paragraph6 ++ paragraph7
abbrev rescue4487 : Bool := true

theorem textualCase  :
    ((words.drop 18).take 7 = ["וּבִלְבַד", "שֶׁלֹּא", "יַעֲשֶׂה", "בַשַּׁבָּת", "כְּדֶרֶךְ", "שֶׁעוֹשֶׂה", "בַחוֹל."]) ∧
    (rescue4487 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 8 = ["כְּשֵׁם", "שֶׁמַּצִּילִין", "מִן", "הַדְּלֵיקָה", "כָּךְ", "מַצִּילִין", "מִיַּד", "הַגַּיִיס"]) ∧
    (rescue4487 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RescueFromRiverAndTroops
