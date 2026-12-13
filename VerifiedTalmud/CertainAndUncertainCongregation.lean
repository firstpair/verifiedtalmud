import VerifiedTalmud.Catalog
/-! 4:3:4. In Rabbi Yirmeya’s report from Rabbi Shmuel bar Rav Yitzḥak, holding the person’s status fixed, uncertainty about the congregation changes the outcome exactly for someone covered by the specified restriction. When the person falls under the restriction, absence of that bar identifies the doubtful category. Without that premise the same absence cannot resolve the status of the congregation. -/
namespace Talmud.CertainAndUncertainCongregation
open Catalog

def words : List String := ["רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְּרִבִּי", "לִעֶזֶר", "דִּבְרֵי", "חֲכָמִים.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "לֹא", "יָבֹא", "מַמְזֵר", "בִּקְהַל", "יי.", "בְּקָהָל", "בָּרוּר", "אֵינוֹ", "בָא.", "בָּא", "הוּא", "בִקְהַל", "סָפֵק."]

def barred (subject certain : Bool) := subject && certain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 9).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 12).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 17).take 5 = ["לֹא", "יָבֹא", "מַמְזֵר", "בִּקְהַל", "יי."] ∧
     (words.drop 22).take 8 = ["בְּקָהָל", "בָּרוּר", "אֵינוֹ", "בָא.", "בָּא", "הוּא", "בִקְהַל", "סָפֵק."]) ∧
    (barred s true ≠ barred s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 22).take 4 = ["בְּקָהָל", "בָּרוּר", "אֵינוֹ", "בָא."] ∧
     (words.drop 26).take 4 = ["בָּא", "הוּא", "בִקְהַל", "סָפֵק."]) ∧
    ((barred true c = false ↔ c = false) ∧ barred false c = barred false (!c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CertainAndUncertainCongregation
