import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 12:3:15. Ulla distinguishes where one dies from subsequent transport to the Land.
MODEL: Model the two proposed standards of location, not an assertion of reward. Assume later transfer can change burial location but not the site of death.
-/
namespace Talmud.UllaBurialDistinction
open Catalog

def test (v : Person) (b d t : Prop) := v=«ulla» ∧ (d ∨ (b ∧ t))

def attribution15 : List String := ["עֻללָה", "נְחוּתָה", "הֲוָה.", "אִידְמִיךְ", "תַּמָּן.", "שָׁרֵי", "בְּכִי.", "אָמְרִין", "לֵיהּ.", "מַה", "לָךְ", "בְּכִי.", "אִין", "מַסְקוּן", "לָךְ.", "אֲמַר", "לוֹן.", "וּמָה", "הֲנָיָיה", "אִית", "לִי.", "וַאֲנָא", "מוֹבַד", "מַרְגְלִיתִי", "גַּוא", "אַרְעָא", "מְסָאבְתָא.", "לֹא", "דָמֵי", "הַפּוֹלְטָהּ", "לְחֵיק", "אִמּוֹ", "לַפּוֹלְטָהּ", "בְּחֵיק", "נָכְרִיָּה.", "רִבִּי", "מֵאִיר", "אִידְמִיךְ", "בְּאַסְּיָיא.", "אָמְרִין", "לִבְנֵי", "אַרְעָא", "דְּיִשְׂרָאֵל", "דִּי", "דָא", "מְשִׁיחְכוֹן", "דִּידְכוֹן.", "וְאֲפִילוּ", "כֵן", "אֵמַר", "לוֹן.", "יְהַבוֹן", "עַרְסִי", "עַל", "גֵּיף", "יַמָּא.", "דִּכְתִיב", "כִּי", "הוּא", "עַל", "יַמִּים", "יְסָדָהּ", "וְעַל", "נְהָרוֹת", "יְכוֹנְנֶהָ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution15.drop 35).take 2 = ["רִבִּי", "מֵאִיר"]) else
  false

theorem criterion (d t : Prop) :
    (participant «rabbi-meir» = true) ∧
    (test «ulla» True d t ∧ ¬test «ulla» False d t ↔ ¬d ∧ t) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (b d : Prop) :
    (participant «rabbi-meir» = true) ∧
    ((test «ulla» b d True ↔ test «ulla» b d False) ↔ ¬b ∨ d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.UllaBurialDistinction
