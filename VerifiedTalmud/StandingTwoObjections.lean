import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 3:3:11. Rabbi Hila and Rabbi Yaakov bar Idi rise and are met with two objections.
MODEL: Test a defense of the conduct requiring both elder status and avoidance of the Torah objection. This formalizes the force of the objections, not the two rabbis’ motives.
-/
namespace Talmud.StandingTwoObjections
open Catalog

def test (v w : Person) (e t : Prop) := v=«rabbi-ila-jerusalem» ∧ w=«rabbi-yaakov-b-idi» ∧ (e ∧ ¬t)

def attribution11 : List String := ["אָמַר", "רִבִּי", "לָעְזָר.", "אֵין", "הַתּוֹרָה", "עוֹמֶדֶת", "מִפְּנֵי", "בְּנָהּ.", "שְׁמוּאֵל", "אָמַר", "אֵין", "עוֹמְדִין", "מִפְּנֵי", "חָבֵר.", "רִבִּי", "הִילָא", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "הֲווֹן", "יְתִיבִין.", "עָבַר", "שְׁמוּאֵל", "בַּר", "בָּא", "וְקָמוּ", "לוֹן", "מִן", "קוֹמוֹי.", "אָמַר", "לוֹן.", "תַּרְתֵּיי", "גַּבְּכוֹן.", "חָדָא", "שֶׁאֵינִי", "זָקֵן.", "וְחָדָא", "שֶׁאֵין", "הַתּוֹרָה", "עוֹמֶדֶת", "מִפְּנֵי", "בְּנָהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution11.drop 1).take 2 = ["רִבִּי", "לָעְזָר."]) else
  if p = «shmuel-(amora)» then decide ((attribution11.drop 8).take 2 = ["שְׁמוּאֵל", "אָמַר"]) else
  if p = «rav-shmuel-b-abba» then decide ((attribution11.drop 23).take 3 = ["שְׁמוּאֵל", "בַּר", "בָּא"]) else
  false

theorem criterion (e t : Prop) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-shmuel-b-abba» = true) ∧
    (¬test «rabbi-ila-jerusalem» «rabbi-yaakov-b-idi» True t ∧ ¬test «rabbi-ila-jerusalem» «rabbi-yaakov-b-idi» e False ↔ ¬e ∧ t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-ila-jerusalem»,«rabbi-yaakov-b-idi»] at * <;> grind

theorem boundary (e t : Prop) (_h : ¬test «rabbi-ila-jerusalem» «rabbi-yaakov-b-idi» e t) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-shmuel-b-abba» = true) ∧
    (test «rabbi-ila-jerusalem» «rabbi-yaakov-b-idi» (¬e) (¬t) ↔ ¬e ∧ t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-ila-jerusalem»,«rabbi-yaakov-b-idi»] at * <;> grind

end Talmud.StandingTwoObjections
