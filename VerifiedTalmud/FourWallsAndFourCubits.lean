import VerifiedTalmud.Catalog
/-! 3:3:9. In the three opening tests, Rabbi Yehuda requires precisely the conjunction of what Rabbi and Rabbi Shimon require separately. Exactly one of the three tests passes whenever the wall and size conditions disagree. There is then no second vote for inclusion. -/
namespace Talmud.FourWallsAndFourCubits
open Catalog

def words : List String := ["רִבִּי", "אוֹמֵר", "אַרְבַּע", "אַמּוֹת", "אַף", "עַל", "פִּי", "שֶׁאֵין", "שָׁם", "אַרְבַּע", "דַּפְנוֹת.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "אַרְבַּע", "דַּפְנוֹת", "אַף", "עַל", "פִּי", "שֶׁאֵין", "שָׁם", "אַרְבַּע", "אַמּוֹת.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַרְבַּע", "אַמּוֹת", "וְאַרְבַּע", "דַּפְנוֹת.", "וְכֵן", "הָיָה", "רִבִּי", "יוּדָה", "מְחַיֵיב", "בִּמְזוּזָה.", "מִסְתַּבְּרָא", "רִבִּי", "יוּדָה", "יוֹדֵי", "לְאִילֵּין", "רַבָּנִין.", "אִילֵּין", "רַבָּנִין", "לֹא", "יוֹדוּן", "לְרִבִּי", "יוּדָה.", "אַף", "עַל", "פִּי", "שֶׁיֵּשׁ", "שָׁם", "אַרְבַּע", "אַמּוֹת", "וְאַרְבַּע", "דַּפְנוֹת", "שֶׁהוּא", "פָטוּר", "מִן", "הַמְזוּזָה", "וְאֵינוֹ", "טוֹבֵל", "לְמַעְשְׂרוֹת."]

def qualifies (p : Person) (size walls : Bool) := if p = «rabi» then size else if p = «shimon-bar-yochai» then walls else size && walls

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רִבִּי", "אוֹמֵר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 7 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַרְבַּע", "אַמּוֹת", "וְאַרְבַּע", "דַּפְנוֹת."]) ∧
    (qualifies «rabbi-yehudah-b-ilai» s w = true ↔ qualifies «rabi» s w = true ∧ qualifies «shimon-bar-yochai» s w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (s w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 9 = ["אַרְבַּע", "אַמּוֹת", "אַף", "עַל", "פִּי", "שֶׁאֵין", "שָׁם", "אַרְבַּע", "דַּפְנוֹת."] ∧
     (words.drop 14).take 9 = ["אַרְבַּע", "דַּפְנוֹת", "אַף", "עַל", "פִּי", "שֶׁאֵין", "שָׁם", "אַרְבַּע", "אַמּוֹת."]) ∧
    (s ≠ w ↔ qualifies «rabi» s w ≠ qualifies «shimon-bar-yochai» s w ∧ qualifies «rabbi-yehudah-b-ilai» s w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.FourWallsAndFourCubits
