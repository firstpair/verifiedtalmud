import VerifiedTalmud.Catalog
/-! 10:1:5. Rabbi Hoshaya contrasts a proportional gain with Rabbi Yehuda’s treatment of odor removal. If both original values are multiplied by the same natural rate to obtain their gains, the proportionality equation holds. With positive leek value, assigning all positive gain to fish violates that proportionality equation. Treating the leeks solely as removing an odor is a different premise. -/
namespace Talmud.LeeksAndTheIncreaseInValue
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן", "דָּגִים", "שֶׁנִּתְבַּשְּׁלוּ", "עִם", "הַקֵּפַלּוֹטוֹת", "שֶׁל", "מַעֲשֵׂר", "שֵׁנִי", "וְהִשְׁבִיחוּ", "הַשֶּׁבַח", "לְפִי", "חֶשְׁבּוֹן.", "אָמַר", "רִבִּי", "הוֹשַׁעְיָה", "מַתְנִיתִין", "דְּלֹא", "כְרִבִּי", "יוּדָה", "דְּתַנִּינָן", "רִבִּי", "יוּדָה", "מַתִּיר", "בְּצַחֲנָה", "שֶׁאֵינָהּ", "אֶלָּא", "לִיטּוֹל", "אֶת", "הַזּוֹהֲמָה."]

def apportioned (fish leeks fishGain leekGain : Nat) := fish*leekGain = leeks*fishGain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 14).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 2 = ["כְרִבִּי", "יוּדָה"]) else
  false

theorem textualCase (f l r : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 11 = ["דָּגִים", "שֶׁנִּתְבַּשְּׁלוּ", "עִם", "הַקֵּפַלּוֹטוֹת", "שֶׁל", "מַעֲשֵׂר", "שֵׁנִי", "וְהִשְׁבִיחוּ", "הַשֶּׁבַח", "לְפִי", "חֶשְׁבּוֹן."] ∧
     (words.drop 16).take 4 = ["מַתְנִיתִין", "דְּלֹא", "כְרִבִּי", "יוּדָה"]) ∧
    (apportioned f l (f*r) (l*r)) := by
  refine ⟨by decide, ?_⟩
  unfold apportioned
  ac_rfl

theorem consequence (f l g : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 3 = ["הַשֶּׁבַח", "לְפִי", "חֶשְׁבּוֹן."] ∧
     (words.drop 25).take 5 = ["שֶׁאֵינָהּ", "אֶלָּא", "לִיטּוֹל", "אֶת", "הַזּוֹהֲמָה."]) ∧
    (0 < l → 0 < g → ¬ apportioned f l g 0) := by
  refine ⟨by decide, ?_⟩
  intro hl hg
  unfold apportioned
  rw [Nat.mul_zero]
  exact Nat.ne_of_lt (Nat.mul_pos hl hg)

end Talmud.LeeksAndTheIncreaseInValue
