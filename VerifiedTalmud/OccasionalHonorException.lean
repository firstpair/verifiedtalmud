import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 3:3:7. Rabbi Yose ben Abun’s report follows the distinction between ordinary honor and the occasional arrival of those performing commandments.
MODEL: Compare the ordinary no-loss condition with the infrequent occasion exception. Model whether cost bars standing, not every requirement to rise.
-/
namespace Talmud.OccasionalHonorException
open Catalog

def test (v : Person) (u o : Prop) (c : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ (c=0 ∨ (u ∧ o))

def attribution7 : List String := ["וְלֹא", "כֵן", "תַּנֵּי", "תָקוֹם", "וְהָדַרְתָּ.", "מַה", "קִימָה", "שֶׁאֵין", "בָּהּ", "חִסָּרוֹן", "כִּיס", "אַף", "הִידּוּר", "שֶׁאֵין", "בָּהּ", "חִסָּרוֹן", "כִּיס.", "שַׁנְיָיא", "הִיא", "הָכָא", "שֶׁהוּא", "אַחַת", "לְקִיצִּים.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "חוּנָא", "בַּר", "חִיָיא.", "בּוֹא", "וּרְאֵה", "כַּמָּה", "גָדוֹל", "כּוֹחָן", "שֶׁלְּעוֹשֵׂי", "מִצְווֹת.", "שֶׁמִּפְּנֵי", "זָקֵן", "אֵין", "עוֹמְדִין", "וּמִפְּנֵי", "עוֹשֵׂי", "מִצְווֹת", "עוֹמְדִין.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "אִילֵּין", "דְּקַיְימִין", "מִן", "קוֹמֵי", "מֵיתָא", "לָא", "מִן", "קוֹמֵי", "מֵיתָא", "אִינּוּן", "קַיָימִין", "לוֹן", "אֶלָּא", "מִן", "קוֹמֵי", "אִילֵּין", "דִּגְמָלִים", "לֵיהּ", "חֶסֶד."]

def participant (p : Person) : Bool :=
  if p = «huna-bar-hiyya-on-honor» then decide ((attribution7.drop 28).take 4 = ["רִבִּי", "חוּנָא", "בַּר", "חִיָיא."]) else
  false

theorem criterion (o : Prop) (c : Nat) :
    (participant «huna-bar-hiyya-on-honor» = true) ∧
    (test «rebbi-yose-b-rebbu-abun» True o c ∧ ¬test «rebbi-yose-b-rebbu-abun» False o c ↔ o ∧ 0<c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (u : Prop) (c : Nat) :
    (participant «huna-bar-hiyya-on-honor» = true) ∧
    ((test «rebbi-yose-b-rebbu-abun» u True c ↔ test «rebbi-yose-b-rebbu-abun» u False c) ↔ ¬u ∨ c=0) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.OccasionalHonorException
