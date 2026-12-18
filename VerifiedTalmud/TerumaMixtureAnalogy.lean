import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 5:1:13. Rabbi Yose bar Hanina distinguishes contact from carrying and the reply contests transfer to teruma based on possible conversion.
MODEL: Test an inference from the meat comparison requiring both a residual effect and inability of the surrounding material to acquire the other status. No claim about other laws of mixtures.
-/
namespace Talmud.TerumaMixtureAnalogy
open Catalog

def test (v : Person) (r c : Prop) := v=«rabbi-yose-b-chanina» ∧ (r ∧ ¬c)

def attribution13 : List String := ["רִבִּי", "בָּא", "בַּר", "מָמָל", "בָּעֵי", "וְלֵית", "הָדָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "דְּאָמַר", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה", "נְבֵילָה", "בְטֵלָה", "בִּשְׁחִיטָה", "בָּטֵל", "מַגָּעָהּ", "וְהֶסֵֵּיטָהּ", "לֹא", "בָטֵל", "לְפִי", "שֶׁאֵיפְשַׁר", "לִשְׁחוּטָה", "שֶׁתֵּיעָשֶׂה", "נְבֵילָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "תַּמָּן", "אֵיפְשַׁר", "לִשְׁחִיטָה", "שֶׁתֵּיעָשֶׂה", "נְבֵילָה", "בְּרַם", "הָכָא", "אֶיפְשַׁר", "לְחוּלִין", "לֵעָשׂוֹת", "תְּרוּמָה.", "אָמַר", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "סִימוֹן", "קְשִׁיָיתָהּ", "וְרִבִּי", "בָּא", "בַּר", "מָמָל", "קִיְימָהּ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((attribution13.drop 0).take 4 = ["רִבִּי", "בָּא", "בַּר", "מָמָל"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution13.drop 31).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי", "תַּמָּן"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution13.drop 46).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-simon» then decide ((attribution13.drop 48).take 2 = ["רִבִּי", "סִימוֹן"]) else
  false

theorem criterion (r c : Prop) :
    (participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-simon» = true) ∧
    (test «rabbi-yose-b-chanina» r False ∧ ¬test «rabbi-yose-b-chanina» r c ↔ r ∧ c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (r c : Prop) :
    (participant «rebbi-abba-b-rebbi-mamal» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-simon» = true) ∧
    ((test «rabbi-yose-b-chanina» r c ↔ test «rabbi-yose-b-chanina» (¬r) c) ↔ c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.TerumaMixtureAnalogy
