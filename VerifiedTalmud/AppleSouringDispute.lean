import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 10:1:7. Rabbi Abbahu reports Rabbi Yose bar Hanina’s restriction of the souring dispute to juice.
MODEL: Restrict to juice versus solid pulp in the cited case. Let j indicate juice, r the permissive position of Rabbi Yose and p permission. Treat plain permission with pulp as common ground.
-/
namespace Talmud.AppleSouringDispute
open Catalog

def test (v w : Person) (j r p : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yose-b-chanina» ∧ ((r → p) ∧ (¬j → p) ∧ (j ∧ ¬r → ¬p))

def attribution7 : List String := ["תַּפּוּחַ", "שֶׁרִיסְּקוֹ", "וּנְתָנוֹ", "לְתוֹךְ", "עִיסָּה", "וְחִימִיצָהּ", "הֲרֵי", "זוֹ", "אֲסוּרָה.", "תַּנֵּי", "רִבִּי", "יוֹסֵי", "מַתִּיר.", "רִבִּי", "אָחָא", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה", "מַה", "פְלִיגִין", "בִּמְחַמֵּץ", "בְּמֵימָיו", "אֲבָל", "בִּמְחַמֵּץ", "בְּגוּפוֹ", "מוּתָּר.", "כְּמַה", "דְּרִבִּי", "יוֹסֵי", "אָמַר", "תַּמָּן", "אֵין", "חִימּוּצוֹ", "חִימּוּץ", "בָּרוּר.", "כֵּן", "הוּא", "אוֹמֵר", "הָכָא", "אֵין", "תַּבְשִׁילוֹ", "תַּבְשִׁיל", "בָּרוּר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution7.drop 10).take 3 = ["רִבִּי", "יוֹסֵי", "מַתִּיר."]) else
  if p = «rav-aha» then decide ((attribution7.drop 13).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem criterion (j p : Prop) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rav-aha» = true) ∧
    (test «rabbi-abahu» «rabbi-yose-b-chanina» j True p ∧ test «rabbi-abahu» «rabbi-yose-b-chanina» j False p ↔ ¬j ∧ p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-abahu»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (j r : Prop) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rav-aha» = true) ∧
    (test «rabbi-abahu» «rabbi-yose-b-chanina» j r True ∧ test «rabbi-abahu» «rabbi-yose-b-chanina» (¬j) r False ↔ ¬j ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-abahu»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.AppleSouringDispute
