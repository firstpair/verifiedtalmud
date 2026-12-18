import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:1:10. Zeira invokes mutual dependence to infer liability before the lot from the absence of an expected exception.
MODEL: Make completeness of the teaching and applicability to this stage explicit. The subsequent distinction between stages tests the latter premise.
-/
namespace Talmud.BullLotInference
open Catalog

def test (v : Person) (e c s x : Prop) := v=«rav-zera» ∧ ((e ∧ c ∧ s → x))

def attribution10 : List String := ["רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בְעָא", "קוֹמֵי", "רִבִּי", "זְעוּרָה.", "שָׁחַט", "אֶת", "הַפָּר", "עַד", "שֶׁלֹּא", "יַגְרִיל", "מָהוּ", "שֶׁיְּהֵא", "חַיָיב.", "אָמַר", "לֵיהּ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "פָּר", "מְעַכֵּב", "אֶת", "הַשָּׂעִיר.", "הַשָּׂעִיר", "מְעַכֵּב", "אֶת", "הַפָּר.", "הָדָא", "אָמְרָה.", "שָׁחַט", "אֶת", "הַפָּר", "עַד", "שֶׁלֹּא", "הִגְרִיל", "חַיָיב.", "אִין", "תֵּימַר.", "פָּטוּר.", "נִיתְנֵי.", "אֵין", "הַשָּׂעִיר", "מְעַכֵּב", "אֶת", "הַפָּר.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "אֵבְדַּיְמִי.", "הָדָא", "דְתֵימַר.", "אֵין", "הַשָּׂעִיר", "מְעַכֵּב", "אֶת", "הַפָּר", "בְּמַתְּנוֹת", "הַבַּדִּים.", "אֲבָל", "בְּמַתְּנוֹת", "הַפָּרוֹכֶת", "שָׂעִיר", "מְעַכֵּב", "אֶת", "הַפָּר.", "הֵיךְ", "עֲבִידָא.", "שֶׁאֵינוֹ", "יָכוֹל", "לִיתֵּן", "מִדַּם", "הַפָּר", "עַל", "הַפָּרוֹכֶת", "עַד", "שֶׁיִּתֵּן", "מִדַּם", "הַשָּׂעִיר", "עַל", "בֵּין", "הַבַּדִּים."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution10.drop 0).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rebbi-samuel-b-eudaimon» then decide ((attribution10.drop 49).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "אֵבְדַּיְמִי."]) else
  false

theorem criterion (e c s : Prop) (q : test «rav-zera» e c s False) (h : c) :
    (participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rebbi-samuel-b-eudaimon» = true) ∧
    ((e → ¬s) ∧ (s → ¬e)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (c s : Prop) :
    (participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rebbi-samuel-b-eudaimon» = true) ∧
    ((test «rav-zera» True c s False ∧ test «rav-zera» False c s False) ↔ ¬c ∨ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.BullLotInference
