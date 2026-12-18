import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 4:7:10. Rabbi Meir and Rabbi Yehuda give different reports of Rabbi Eliezer while retaining Rabbi Joshua’s permissive verdict.
MODEL: Record the two rulings together under each reporter. For Rabbi Akiva compare only his own decision with Rabbi Joshua’s common answer.
-/
namespace Talmud.TerumahLiftingReports
open Catalog

def test (v : Person) (k e j : Prop) := j ∧ ((v=«rabbi-meir» ∨ v=«rabbi-akiva») ∧ (e ↔ ¬k) ∨ v=«rabbi-yehudah-b-ilai» ∧ ¬e)

def attribution10 : List String := ["הָכָא", "רִבִּי", "לִיעֶזֶר", "מַחְמִיר", "וְרִבִּי", "יְהוֹשֻׁעַ", "מֵיקֵל.", "אָמַר", "רִבִּי", "יוֹחָנָן", "תַּנָּאִין", "אִינּוּן.", "נִמְצֵאת", "אוֹמֵר", "בְּיָדוּעַ", "לֹא", "תַעֲלֶה.", "שֶׁאֵינוֹ", "בְּיָדוּעַ", "תַּעֲלֶה", "דִּבְרֵי", "רִבִּי", "לִיעֶזֶר.", "רִבִּי", "יוֹשׁוּעַ", "אוֹמֵר", "בֵּין", "בְּיָדוּעַ", "בֵּין", "בְּשֶׁאֵינוֹ", "יָדוּעַ", "תַּעֲלֶה", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "בֵּין", "בְּיָדוּעַ", "בֵּין", "בְּשֶׁאֵינוֹ", "יָדוּעַ", "לֹא", "תַעֲלֶה", "דִּבְרֵי", "רִבִּי", "לִיעֶזֶר.", "רִבִּי", "יוֹשׁוּעַ", "אוֹמֵר", "בֵּין", "בְּיָדוּעַ", "בֵּין", "בְּשֶׁאֵינוֹ", "יָדוּעַ", "תַּעֲלֶה.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר", "בְּיָדוּעַ", "לֹא", "תַעֲלֶה", "בְּשֶׁאֵינוֹ", "יָדוּעַ", "תַּעֲלֶה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 8).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution10.drop 0).take 3 = ["הָכָא", "רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution10.drop 4).take 2 = ["וְרִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem criterion (k e j : Prop) (h : test «rabbi-meir» k e j) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (test «rabbi-yehudah-b-ilai» k e j ↔ k) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabbi-akiva»] at * <;> grind

theorem boundary (k e j : Prop) (q : test «rabbi-akiva» k e j) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true) ∧
    (test «rabbi-meir» k e j ∧ ((e ↔ j) ↔ ¬k)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabbi-akiva»] at * <;> grind

end Talmud.TerumahLiftingReports
