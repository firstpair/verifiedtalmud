import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:7:9. Rabbi Akiva disputes the requirement to detail each action. He reads the mention of gold as explanatory.
MODEL: Test sufficiency on this issue alone in an otherwise complete confession. Count distinct actual acts detailed and never infer that detail is forbidden.
-/
namespace Talmud.ConfessionCompleteness
open Catalog

def test (v : Person) (strict : Prop) (acts detailed : Nat) := v=«rabbi-akiva» ∧ detailed≤acts ∧ (strict → detailed=acts)

def attribution9 : List String := ["תַּנֵּי.", "צָרִיךְ", "לִפְרוֹט", "אֶת", "מַעֲשָׂיו.", "דִּבְרֵי", "רִבִּי", "יְהוּדָה", "בֶּן", "בְּתֵירָה.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "אֵינוֹ", "צָרִיךְ", "לִפְרוֹט", "אֶת", "מַעֲשָׂיו.", "מַה", "טַעֲמֵיהּ", "דְּרִבִּי", "יְהוּדָה.", "אָנָּא", "חָטָא", "הָעָם", "הַזֶּה", "חֲטָאָה", "גְדוֹלָה", "וַיַּעֲשׂוּ", "לָהֶם", "אֱלֹהֵי", "זָהָב.", "מַה", "עֲבַד", "לָהּ", "רִבִּי", "עֲקִיבָה.", "מִי", "גָרַם", "לָהֶם.", "אָנִי.", "שֶׁהִרְבֵּיתִי", "לָהֶם", "כֶּסֶף", "וְזָהָב.", "לָמָּה.", "שֶׁאֵין", "חֲמוֹר", "(נוֹקֵק)", "[נוֹהֵק]", "מִתּוֹךְ", "כְּפִיפָה", "שֶׁלְחָרוּבִין."]

def participant (p : Person) : Bool :=
  if p = «judah-ben-bathyra-confession» then decide ((attribution9.drop 6).take 4 = ["רִבִּי", "יְהוּדָה", "בֶּן", "בְּתֵירָה."]) else
  false

theorem criterion (a d : Nat) :
    (participant «judah-ben-bathyra-confession» = true) ∧
    (test «rabbi-akiva» False a d ∧ ¬test «rabbi-akiva» True a d ↔ d<a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a d k : Nat) (h : test «rabbi-akiva» False a d) :
    (participant «judah-ben-bathyra-confession» = true) ∧
    (test «rabbi-akiva» True a (d+k) ↔ k=a-d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ConfessionCompleteness
