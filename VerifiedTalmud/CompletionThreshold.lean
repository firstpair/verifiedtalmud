import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:1:12. Rabbi Shimon ben Elazar contrasts completion with the initial any-amount rule.
MODEL: Fix a positive amount required to finish one task in integral units.
-/
namespace Talmud.CompletionThreshold
open Catalog

def test (v : Person) (n x : Nat) := v=«rabbi-shimon-b-elazar» ∧ (0<n ∧ n≤x)

def attribution12 : List String := ["דְּתַנֵּי.", "הַגּוֹרֵר", "הַקּוֹדֵחַ", "הַקּוֹצֵץ", "כָּל", "שֶׁהוּא", "בַשַּׁבָּת", "חַיָיב.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "הַגּוֹרֵר", "עַד", "שֶׁיִּגּוֹר", "כָּל", "צוֹרְכוֹ.", "הַקּוֹדֵחַ", "עַד", "שֶׁיִּקְדַּח", "כָּל", "צוֹרְכוֹ.", "הַקּוֹצֵץ", "עַד", "שֶׁיְּקַצֵּץ", "כָּל", "צוֹרְכוֹ.", "וְהַמְעַבֵּד", "אֶת", "הָעוֹר", "עַד", "שֶׁיְּעַבֵּד", "כָּל", "צוֹרְכוֹ.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "לֹא", "אַתְיָא", "אֶלָּא", "כְרִבִּי", "שִׁמְעוֹן.", "דְּרִבִּי", "שִׁמְעוֹן", "לֹא", "עָבַד", "מִקְצַת", "מְלָאכָה", "כְכוּלָּהּ.", "וְרַבָּנִין", "עָבְדִין", "מִקְצַת", "מְלָאכָה", "כְכוּלָּהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((attribution12.drop 36).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  if p = «shimon-bar-yochai» then decide ((attribution12.drop 43).take 2 = ["כְרִבִּי", "שִׁמְעוֹן."]) else
  false

theorem criterion (n x : Nat) (h : 0<n) :
    (participant «rabbi-yaakov-b-acha» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (0<x ∧ ¬test «rabbi-shimon-b-elazar» n x ↔ 0<x ∧ x<n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n x k : Nat) (_h : 0<x) (_q : ¬test «rabbi-shimon-b-elazar» n x) (r : 0<n) :
    (participant «rabbi-yaakov-b-acha» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (test «rabbi-shimon-b-elazar» n (x+k) ↔ n-x≤k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.CompletionThreshold
