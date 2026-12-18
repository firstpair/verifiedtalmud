import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:6:3–5. Evaluate the son’s fallback as a conditional undertaking. Assume capacity to undertake the second vow when invoked. This answers the question posed to Rabban Shimon ben Gamliel without settling the age boundary or identifying the later speaker. -/
namespace Talmud.ConditionalNazir
open Catalog

def reply (examiner : Person) (father valid : Prop) :=
  examiner = «rabban-shimon-b-gamliel-(ii)» ∧ (father ∨ (¬father ∧ valid))
def attribution5 : List String := ["מָהוּ", "שֶׁתָּחוּל", "עָלָיו", "נְזִירוּתוֹ", "וּנְזִירוּת", "אָבִיו", "כְּאַחַת.", "מַעֲשֶׂה", "בְּירִבִּי", "חֲנִינָה", "בֶּן", "חֲנִינָה", "שֶׁהַדִירוֹ", "אָבִיו", "וְהָיָה", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "בּוֹדְקוֹ", "אִם", "הֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת.", "אָמַר", "לוֹ.", "מִפְּנֵי", "מַה", "אַתָּה", "בּוֹדְקֵינִי.", "אִם", "נְזִירוּת", "אַבָּא", "עָלַי", "הֲרֵינִי", "נָזִיר", "וְאִם", "לָאו", "הֲרֵינִי", "נָזִיר", "מִכְּבָר.", "עָמַד", "רַבָּן", "גַּמְלִיאֵל", "וּנְשָׁקוֹ", "עַל", "רֹאשׁוֹ", "וְאָמַר", "לוֹ.", "בָּטוּחַ", "אֲנִי", "שֶׁאֵי", "אַתְּ", "יוֹצֵא", "מִן", "הַזִּיקְנָה", "עַד", "שֶׁתּוֹרֶה", "הוֹרָאוֹת", "בְיִשְׂרָאֵל.", "אָמַר", "רִבִּי", "אֶלְעָזָר", "בַּר", "צָדוֹק.", "אֲנִי", "רְאִיתִיו", "יוֹשֵׁב", "וְדוֹרֵשׁ", "בְּיַבְנֶה."]

def participant (p : Person) : Bool :=
  if p = «hanina-ben-hanina-nazir» then decide ((attribution5.drop 8).take 4 = ["בְּירִבִּי", "חֲנִינָה", "בֶּן", "חֲנִינָה"]) else
  if p = «rabban-gamliel» then decide ((attribution5.drop 41).take 3 = ["עָמַד", "רַבָּן", "גַּמְלִיאֵל"]) else
  if p = «eleazar-bar-zadok-yavneh» then decide ((attribution5.drop 61).take 4 = ["רִבִּי", "אֶלְעָזָר", "בַּר", "צָדוֹק."]) else
  false

theorem reduce (f v : Prop) : reply «rabban-shimon-b-gamliel-(ii)» f v ↔ f ∨ v := by
  classical
  by_cases h : f <;> simp [reply,h]
theorem robust (v : Prop) : (participant «hanina-ben-hanina-nazir» = true ∧
     participant «rabban-gamliel» = true ∧
     participant «eleazar-bar-zadok-yavneh» = true) ∧
    ((∀ f, reply «rabban-shimon-b-gamliel-(ii)» f v) ↔ v) := by
  refine ⟨by decide, ?_⟩
  simp [reduce]; exact ⟨fun h => (h False).resolve_left id,fun h _ => .inr h⟩
theorem distinct (f v : Prop) (h : reply «rabban-shimon-b-gamliel-(ii)» f v) : (participant «hanina-ben-hanina-nazir» = true ∧
     participant «rabban-gamliel» = true ∧
     participant «eleazar-bar-zadok-yavneh» = true) ∧
    ((¬f ↔ (¬f ∧ v))) := by
  refine ⟨by decide, ?_⟩
  rw [reduce] at h; grind

end Talmud.ConditionalNazir
