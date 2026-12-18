import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:5:4. Shmuel’s analogy from sacred vessels supplies an additional objection to Rabbi Zeira’s service.
MODEL: Model the transfer to this instance under priestly status and use of service, separately from the rebuke about mockery. The conclusion is misuse in the sense of the reported argument.
-/
namespace Talmud.PriestlyServiceInference
open Catalog

def test (v w : Person) (p s m : Prop) := v=«shmuel-(amora)» ∧ w=«rav-zera» ∧ (p ∧ s → m)

def attribution4 : List String := ["אַבָּא", "בַּר", "בַּר", "חָנָה", "וְרַב", "חוּנָא", "הֲווּן", "יָתְבִין", "אָכְלִין.", "וַהֲוָה", "רִבִּי", "זְעִירָא", "קָאִים", "מְשַׁמֵּשׁ", "קוֹמֵיהוֹן", "עָלוּ", "וְטָעִין", "תְּרַוֵּיהוֹן", "בְּחָדָא", "יָדָא.", "אֲמַר", "לֵיהּ", "אַבָּא", "בַּר", "בַּר", "חָנָה", "מַה", "יָדֵיךְ", "חוֹרִיתָא", "קְטָעִין.", "וְכָעַס", "עִילוֹי", "אָבוֹי.", "אֲמַר", "לֵיהּ", "לָא", "מִיסְתָּךְ", "דְּאַתְּ", "רְבִיעַ", "וְהוּא", "קָאִים", "מְשַׁמֵּשׁ.", "וְעוֹד", "דְּהוּא", "כֹּהֵן", "וְאָמַר", "שְׁמוּאֵל", "הַמִּשְׁתַּמֵּשׁ", "בִּכְהוּנָּה", "מָעַל", "אַתְּ", "מֵיקַל", "לֵיהּ.", "גְּזֵירָה", "דְּהוּא", "רְבַע", "וְאַתְּ", "קָאִים", "וּמְשַׁמֵּשׁ", "תַּחְתּוֹי.", "מְנַיִין", "הַמִּשְׁתַּמֵּשׁ", "בִּכְהוּנָּה", "מָעַל.", "רִבִּי", "אָחָא", "בְשֵׁם", "שְׁמוּאֵל", "אָמַר", "וָאֹמְרָה", "לָהֶם", "אַתֶּם", "קוֹדֶשׁ", "לַיי", "וְהַכֵּלִים", "קוֹדֶשׁ.", "מַה", "כֵּלִים", "הַמִּשְׁתַּמֵּשׁ", "בָּהֶן", "מָעַל.", "אַף", "הַמִּשְׁתַּמֵּשׁ", "בִּכְהוּנָּה", "מָעַל."]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution4.drop 0).take 5 = ["אַבָּא", "בַּר", "בַּר", "חָנָה", "וְרַב"]) else
  if p = «rav-huna» then decide ((attribution4.drop 4).take 2 = ["וְרַב", "חוּנָא"]) else
  if p = «rav-aha» then decide ((attribution4.drop 64).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «ezra» then decide ((attribution4.drop 69).take 4 = ["וָאֹמְרָה", "לָהֶם", "אַתֶּם", "קוֹדֶשׁ"]) else
  false

theorem criterion (p s : Prop) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-aha» = true ∧
     participant «ezra» = true) ∧
    (test «shmuel-(amora)» «rav-zera» p s True ∧ ¬test «shmuel-(amora)» «rav-zera» p s False ↔ p ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rav-zera»] at * <;> grind

theorem boundary (p s m : Prop) (q : test «shmuel-(amora)» «rav-zera» p s m) (h : p) (k : ¬m) :
    (participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-huna» = true ∧
     participant «rav-aha» = true ∧
     participant «ezra» = true) ∧
    (¬s ∧ test «shmuel-(amora)» «rav-zera» p False m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rav-zera»] at * <;> grind

end Talmud.PriestlyServiceInference
