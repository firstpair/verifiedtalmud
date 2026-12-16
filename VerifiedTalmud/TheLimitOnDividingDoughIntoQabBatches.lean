import VerifiedTalmud.Catalog
/-! 3:1:3. The explanation invokes inability to prepare the dough in purity. For a contemplated division, being able to prepare it in purity removes that ground for exception. Limit the model to the objection to deliberate subdivision into qab-sized batches in this argument. Lack of this objection alone does not establish a general permission. -/
namespace Talmud.TheLimitOnDividingDoughIntoQabBatches
open Catalog

def words : List String := ["וְהָדָא", "אָמְרָה", "מִי", "שֶׁאֵינוֹ", "יָכוֹל", "לַעֲשׂוֹת", "עִיסָּתוֹ", "בְטָהֳרָה", "מִפְּנֵי", "שֶׁאֵינוֹ", "יָכוֹל.", "הָא", "אִם", "הָיָה", "יָכוֹל", "לֹא", "בְדָא.", "הָדָא", "אָמְרָה", "שֶׁאָסוּר", "לְאָדָם", "לַעֲשׂוֹת", "עִיסָּתוֹ", "קַבִּין."]

abbrev objection1035 (able divides : Bool) := able && divides

theorem textualCase (a : Bool) :
    ((words.drop 2).take 9 = ["מִי", "שֶׁאֵינוֹ", "יָכוֹל", "לַעֲשׂוֹת", "עִיסָּתוֹ", "בְטָהֳרָה", "מִפְּנֵי", "שֶׁאֵינוֹ", "יָכוֹל."] ∧
     (words.drop 11).take 6 = ["הָא", "אִם", "הָיָה", "יָכוֹל", "לֹא", "בְדָא."]) ∧
    (objection1035 a true = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a d : Bool) :
    ((words.drop 17).take 7 = ["הָדָא", "אָמְרָה", "שֶׁאָסוּר", "לְאָדָם", "לַעֲשׂוֹת", "עִיסָּתוֹ", "קַבִּין."]) ∧
    (objection1035 a d = true ↔ a = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.TheLimitOnDividingDoughIntoQabBatches
