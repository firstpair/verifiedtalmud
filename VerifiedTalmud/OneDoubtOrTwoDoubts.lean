import VerifiedTalmud.Catalog
/-! 16:1:4. The input is Rabbi Yehoshua’s view and the number of doubts. The first tanna sees one doubt, male or female, and a Torah doubt is treated strictly. He counts two doubts, male or female and viable or not, and a double doubt in Torah law is lenient. -/
namespace Talmud.OneDoubtOrTwoDoubts
open Catalog

def words : List String := ["יָצָאת", "מְלֵיאָה", "חוֹשֶׁשֶׁת.", "שֶׁהוּא", "סָפֵק", "אֶחָד.", "סָפֵק", "זָכָר", "סָפֵק", "נְקֵיבָה.", "סָפֵק", "מִדְּבַר", "תּוֹרָה", "לְהַחֲמִיר.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "אֵינָהּ", "חוֹשֶׁשֶׁת.", "שֶׁהֵן", "שְׁנֵי", "סְפֵיקוֹת.", "סָפֵק", "זָכָר", "סָפֵק", "נְקֵיבָה.", "סָפֵק", "בֶן", "קַיָימָא", "סָפֵק", "אֵינוֹ", "בֶן", "קַיָימָא.", "שְׁתֵּי", "סְפֵיקוֹת", "מִדִּבְרֵי", "תוֹרָה", "לְהָקֵל."]

abbrev mustWait (yehoshuaView : Bool) (doubts : Nat) : Bool := !yehoshuaView || decide (doubts < 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 14).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 3 = ["שֶׁהוּא", "סָפֵק", "אֶחָד."]) ∧
    (mustWait false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 33).take 5 = ["שְׁתֵּי", "סְפֵיקוֹת", "מִדִּבְרֵי", "תוֹרָה", "לְהָקֵל."]) ∧
    (mustWait true 2 = false ∧ mustWait true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneDoubtOrTwoDoubts
