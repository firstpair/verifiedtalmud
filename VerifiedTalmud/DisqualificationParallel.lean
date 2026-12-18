import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:6:7. Rabbi Yose gives parallel positive and negative tests of disqualification.
MODEL: Restrict the correspondence to the cases at the opening of the chapter in the reported interpretation. Treat the effects on others and on oneself as separate decisions.
-/
namespace Talmud.DisqualificationParallel
open Catalog

def test (v : Person) (s o a : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((s → ((o → a) ∧ (¬o → ¬a))))

def attribution7 : List String := ["רִבִּי", "בָּא.", "רַב", "הַמְנוּנָא", "וְרִבִּי", "זְעִירָא", "תְּרֵיהוֹן", "אָמְרִין.", "זֶהוּ", "רֹאשׁוֹ", "שֶׁל", "פֶּרֶק.", "מַה", "אָמַר", "רִבִּי", "יוֹסֵה", "בִּשְׁאָר", "כָּל", "הַדְּבָרִים.", "נִשְׁמְיעִנָהּ", "מִן", "הָדָא.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "כָּל", "שֶׁהוּא", "פוֹסֵל", "עַל", "יְדֵי", "אֲחֵרִים", "פּוֹסֵל", "עַל", "יְדֵי", "עַצְמוֹ.", "וְכָל", "שֶׁאֵינוֹ", "פוֹסֵל", "עַל", "יְדֵי", "אֲחֵרִים", "אֵינוֹ", "פוֹסֵל", "עַל", "יְדֵי", "עַצְמוֹ.", "וְאָמַר", "רִבִּי", "בָּא.", "וְרַב", "הַמְנוּנָא", "וְרִבִּי", "זְעִירָא", "תְּרֵויהוֹן", "אָמְרִין.", "זֶהוּ", "רֹאשׁוֹ", "שֶׁלַּפֶּרֶק."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution7.drop 0).take 3 = ["רִבִּי", "בָּא.", "רַב"]) else
  if p = «hamnuna-overseas-report» then decide ((attribution7.drop 2).take 2 = ["רַב", "הַמְנוּנָא"]) else
  if p = «rav-zera» then decide ((attribution7.drop 4).take 3 = ["וְרִבִּי", "זְעִירָא", "תְּרֵיהוֹן"]) else
  false

theorem criterion (s o a : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «hamnuna-overseas-report» = true ∧
     participant «rav-zera» = true) ∧
    ((test «rabbi-yose-b-chalafta» s o a ∧ ¬test «rabbi-yose-b-chalafta» s o (¬a)) ↔ s ∧ (o ↔ a)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (s o a : Prop) (h : test «rabbi-yose-b-chalafta» s o a) :
    (participant «rabbi-abba» = true ∧
     participant «hamnuna-overseas-report» = true ∧
     participant «rav-zera» = true) ∧
    ((test «rabbi-yose-b-chalafta» s (¬o) (¬a) ∧ (test «rabbi-yose-b-chalafta» s (¬o) a ↔ ¬s))) := by
  refine ⟨by decide, ?_⟩
  by_cases ho : o <;> by_cases ha : a <;> simp [test, ho, ha] at * <;> grind

end Talmud.DisqualificationParallel
