import VerifiedTalmud.Catalog
/-! 7:3:2. For impurity or an existing admixture mark the affected basket. A true result selects the left basket. Equal inputs are outside the comparison. For the third comparison the adverse status is insufficient quantity for lifting. Negate the sufficiency flags before applying the rule. -/
namespace Talmud.PreservingTheUnaffectedBasket
open Catalog

def words : List String := ["הלכה:", "אַחַת", "טְמֵאָה", "וְאַחַת", "טְהוֹרָה", "אֲנִי", "אוֹמֵר", "לְתוֹךְ", "טְמֵאָה", "נָפְלָה.", "אַחַת", "מְדוּמָּעַת", "וְאַחַת", "אֵינָהּ", "מְדוּמָּעַת", "אֲנִי", "אוֹמֵר", "לַמְּדוּמַּעַת", "נָפְלָה.", "אַחַת", "יֵשׁ", "בָּהּ", "כְּדֵי", "לַעֲלוֹת", "וְאַחַת", "אֵין", "בָּהּ", "כְּדֵי", "לַעֲלוֹת", "אֲנִי", "אוֹמֵר", "לְאוֹתָהּ", "שֶׁאֵין", "בָּהּ", "כְּדֵי", "לַעֲלוֹת", "נָפְלָה."]

abbrev assign442 (leftAffected rightAffected : Bool) : Option Bool := if leftAffected == rightAffected then none else some leftAffected

theorem textualCase (a : Bool) :
    ((words.drop 1).take 9 = ["אַחַת", "טְמֵאָה", "וְאַחַת", "טְהוֹרָה", "אֲנִי", "אוֹמֵר", "לְתוֹךְ", "טְמֵאָה", "נָפְלָה."] ∧
     (words.drop 10).take 9 = ["אַחַת", "מְדוּמָּעַת", "וְאַחַת", "אֵינָהּ", "מְדוּמָּעַת", "אֲנִי", "אוֹמֵר", "לַמְּדוּמַּעַת", "נָפְלָה."]) ∧
    (assign442 a (!a) = some a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (l : Bool) :
    ((words.drop 19).take 18 = ["אַחַת", "יֵשׁ", "בָּהּ", "כְּדֵי", "לַעֲלוֹת", "וְאַחַת", "אֵין", "בָּהּ", "כְּדֵי", "לַעֲלוֹת", "אֲנִי", "אוֹמֵר", "לְאוֹתָהּ", "שֶׁאֵין", "בָּהּ", "כְּדֵי", "לַעֲלוֹת", "נָפְלָה."]) ∧
    (assign442 (!l) l = some (!l)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PreservingTheUnaffectedBasket
