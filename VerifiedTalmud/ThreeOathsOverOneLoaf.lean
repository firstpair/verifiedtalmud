import VerifiedTalmud.Catalog
/-! 3:7:1. The first input is the number of oaths, here three; the second marks that he ate. Repeated oaths on one loaf add nothing, so he is liable once. The first flag marks a deliberate breach, the second an oath on an utterance. Code 1 stands for flogging, code 2 for the variable offering, code 0 for neither. -/
namespace Talmud.ThreeOathsOverOneLoaf
open Catalog

def words : List String := ["משנה:", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "כִּכָּר", "זוֹ", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכְלֶנָּה", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכְלֶנָּה", "וַאֲכָלָהּ", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "זוֹ", "הִיא", "שְׁבוּעַת", "בִּיטּוּי", "שֶׁחַיָיבִין", "עַל", "זְדוֹנָהּ", "מַכּוֹת", "וְעַל", "שִׁגְגָתָהּ", "קָרְבָּן", "עוֹלֶה", "וְיוֹרֵד."]

abbrev liability (oaths : Nat) (ate : Bool) : Nat := if ate && decide (oaths > 0) then 1 else 0
abbrev penalty (deliberate utterance : Bool) : Nat := if !utterance then 0 else if deliberate then 1 else 2

theorem textualCase  :
    ((words.drop 12).take 4 = ["וַאֲכָלָהּ", "אֵינוֹ", "חַיָיב", "אֶלָּא"]) ∧
    (liability 3 true = 1 ∧ liability 3 false = 0 ∧ liability 1 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 21).take 8 = ["שֶׁחַיָיבִין", "עַל", "זְדוֹנָהּ", "מַכּוֹת", "וְעַל", "שִׁגְגָתָהּ", "קָרְבָּן", "עוֹלֶה"]) ∧
    (penalty true true = 1 ∧ penalty false true = 2 ∧ penalty d false = 0) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ThreeOathsOverOneLoaf
