import VerifiedTalmud.Catalog
/-! 8:2:3. TEXT Yohanan’s three changes of status before the new registration. -/
namespace Talmud.PassoverChanges
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "הִפְרִישׁ", "פִּסְחוֹ", "עַד", "שֶׁלֹּא", "נִתְגַּיֵיר", "וְנִתְגַּיֵיר.", "עַד", "שֶׁלֹּא", "נִשְׁתַּחְרֵר", "וְנִשְׁתַּחְרֵר.", "עַד", "שֶׁלֹּא", "הֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "וְהֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת.", "צָרִיךְ", "לְהִימָּנוֹת", "עַל", "פֶּסָח", "אַחֵר."]

def lead (n : Nat) := (words.drop n).take 2
def report (p : Person) := p = «rabbi-yochanan-b-napacha» ∧ words[2]? = some "יוֹחָנָן."

theorem three : report «rabbi-yochanan-b-napacha» ∧ lead 5 = lead 9 ∧ lead 9 = lead 13 ∧
    [words[7]?,words[11]?,words[15]?].Nodup := by unfold report; decide

theorem conclusion : report «rabbi-yochanan-b-napacha» ∧ words.drop 21 = ["צָרִיךְ","לְהִימָּנוֹת","עַל","פֶּסָח","אַחֵר."] := by
  unfold report; decide

end Talmud.PassoverChanges
