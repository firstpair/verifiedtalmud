import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 6:2:9. A reservation in a field sale is contrasted with Resh Lakish’s rejection of a separate sale of future tithes.
MODEL: Test support from the reservation route alone, assuming an effective condition must accompany the field sale. Leave the resale question open.
-/
namespace Talmud.ReservedFieldTithes
open Catalog

def test (v : Person) (field condition separate : Prop) := v=«rabbi-shimon-b-lakish» ∧ field ∧ condition ∧ ¬separate

def attribution9 : List String := ["כֹּהֵן", "שֶׁמָּכַר", "שָׂדֶה", "לְיִשְׂרָאֵל", "וְאָמַר", "לוֹ", "עַל", "מְנָת", "שֶׁיְּהוּ", "הַמַּעְשְׂרוֹת", "שֶׁלִּי", "הַמַּעְשְׂרוֹת", "שֶׁלּוֹ.", "מַהוּ", "שֶׁיִּמְכְּרֵם", "לְכֹהֵן.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "דְּאָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הַמּוֹכֵר", "מַעְשְׂרוֹת", "שָׂדֵהוּ", "לַחֲבֵירוֹ", "לֹא", "עָשָׂה", "כְלוּם.", "וְולָדֵי", "שִׁפְחָתוֹ", "לַחֲבֵירוֹ", "לֹא", "עָשָׂה", "כְלוּם.", "עוּבְּרֵי", "בְהֶמְתּוֹ", "לַחֲבֵירוֹ", "לֹא", "עָשָׂה", "כְלוּם.", "אַוֵּיר", "חוֹרֵבָתוֹ", "לַחֲבֵירוֹ", "לֹא", "עָשָׂה", "כְלוּם.", "אֶלָּא", "מוֹכֵר", "לוֹ", "שָׂדֶה", "וּמְשַׁיֵיר", "לוֹ", "מַעְשְׂרוֹתֶיהָ.", "מוֹכֵר", "לוֹ", "שִׁפְחָה", "וּמְשַׁיֵיר", "לוֹ", "וְולָדָהּ.", "מוֹכֵר", "לוֹ", "בְהֵמָה", "וּמְשַׁיֵיר", "לוֹ", "עוּבְּרָהּ.", "מוֹכֵר", "לוֹ", "חוֹרֵבָה", "וּמְשַׁיֵיר", "ל[וֹ]", "אַוֵּירָהּ.", "וְהֵיךְ", "אֵיפְשַׁר", "לָאָדָם", "לִמְכּוֹר", "אַוֵּיר", "חוֹרֵבָתוֹ", "לַחֲבֵירוֹ.", "תִּיפְתָּר", "בְּאוֹמֵר", "לוֹ", "תְּלוֹשׁ", "מִן", "הַחֻרְבָה", "הַזּוּ", "שֶׁתִּקְנֶה", "לְךָ", "אַוֵּירָהּ.", "וְכָא", "קַרְקַע", "לְפָנָיו", "שֶׁהוּא", "אוֹמֵר", "לוֹ", "תְּלוֹשׁ", "מִן", "הַקַּרְקַע", "הַזֶּה", "שֶׁתִּקְנֶה", "אֶחָד", "מֵעֲשָׂרָה", "שֶּׁבּוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution9.drop 20).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem criterion (f c : Prop) :
    (participant «rabbi-abahu» = true) ∧
    (test «rabbi-shimon-b-lakish» f c False ∧ ¬test «rabbi-shimon-b-lakish» f c True ↔ f ∧ c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (f s : Prop) :
    (participant «rabbi-abahu» = true) ∧
    (test «rabbi-shimon-b-lakish» f True s ∧ ¬test «rabbi-shimon-b-lakish» f False s ↔ f ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ReservedFieldTithes
