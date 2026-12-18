import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 3:6:3. Samuel assigns both sanctifications to future acts. Bar Kappara assigns one to a past and one to a future act.
MODEL: Aggregate pairs of sanctifications, counting temporal references rather than distinct garments. Exclude exceptional single endpoints.
-/
namespace Talmud.SanctificationPerspectives
open Catalog

def test (v : Person) (pairs future past : Nat) := v=«shmuel-(amora)» ∧ future=2*pairs ∧ past=0 ∨ v=«bar-kappara» ∧ future=pairs ∧ past=pairs

def attribution3 : List String := ["שְׁמוּאֵל", "אָמַר.", "אַחַת", "פִּשּׁוּט", "וְאַחַת", "לְבוּשׁ", "שְׁתֵּיהֶן", "לָבֹא.", "בַּר", "קַפָּרָא", "אָמַר.", "אַחַת", "לָבֹא", "וְאַחַת", "לְשֶׁעָבַר", "שְׁתֵּיהֶן", "לְבוּשׁ.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הַכֹּל", "מוֹדִין", "בְּקִידּוּשׁ", "הָרִאשׁוֹן", "שֶׁהוּא", "לָבֹא.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הַכֹּל", "מוֹדִין", "בְּקִידּוּשׁ", "הָרִאשׁוֹן", "שֶׁהוּא", "מְעַכֵּב.", "מַה", "טָעֲמָא.", "חוּקַּת", "עוֹלָם", "לְדוֹרוֹתֵיכֶם.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הַכֹּל", "מוֹדִין", "בְּקִידּוּשׁ", "הָאַחֲרוֹן", "שֶׁהוּא", "לְשֶׁעָבַר.", "אָמַר", "רִבִּי", "יוֹסֵה.", "מַתְנִיתָה", "אָמְרָה", "כֵן.", "הֵבִיאוּ", "לוֹ", "בִגְדֵי", "עַצְמוֹ", "וְלָבַשׁ.", "וְיֵשׁ", "אָדָם", "מְקַדֵּשׁ", "יָדָיו", "וְרַגָלָיו", "לִלְבּוֹשׁ", "בִּגָדֵי", "חוֹל.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "וּלְבֵשָׁם.", "לְבִישָׁה", "מְעַכֶּבֶת.", "וְאֵין", "קִידּוּשׁ", "יָדַיִם", "וְרַגָלַיִם", "מְעַכֵּב.", "וְדִכְוָותָהּ.", "לְבִישָׁה", "מְעַכֶּבֶת.", "וְאֵין", "קִידּוּשׁ", "יָדַיִם", "וְרַגָלַיִם", "מְעַכֵּב."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 68).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 50).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  false

theorem criterion (p f q a b : Nat) (_h : test «shmuel-(amora)» p f q) (_k : test «bar-kappara» p a b) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (f+q=a+b ∧ f-a=b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«bar-kappara»] at * <;> grind

theorem boundary (p f q : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test «shmuel-(amora)» p f q ∧ test «bar-kappara» p f q ↔ p=0 ∧ f=0 ∧ q=0) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«bar-kappara»] at * <;> grind

end Talmud.SanctificationPerspectives
