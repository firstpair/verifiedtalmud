import VerifiedTalmud.Catalog
/-! 3:2:4. The number counts separate oblivions; an olive-volume eaten before and one after his appointment in one oblivion make one sacrifice. In two oblivions he is liable for two, even when each olive-volume was only in doubt; the count follows the oblivions. -/
namespace Talmud.OneOblivionAcrossTheAppointment
open Catalog

def words : List String := ["אָכַל", "כְּזַיִת", "עַד", "שֶׁלֹּא", "נִתְמַנֶּה", "וּכְזַיִת", "מִשֶׁנִּתְמַנֶּה.", "בְּהֶעֱלֵם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "סָפֵק", "כְּזַיִת", "עַד", "שֶׁלֹּא", "נִתְמַנֶּה", "וְסָפֵק", "כְּזַיִת", "מִשֶׁנִּתְמַנֶּה.", "בְּעֶלֶם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "בִּשְׁנֵי", "הֶעֱלֵימוֹת", "חַיָיב", "שְׁתַּיִם."]

abbrev sacrificesOwed (oblivions : Nat) : Nat := oblivions

theorem textualCase  :
    ((words.drop 7).take 5 = ["בְּהֶעֱלֵם", "אֶחָד", "אֵינוֹ", "חַיָיב", "אֶלָּא"]) ∧
    (sacrificesOwed 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 27).take 3 = ["בִּשְׁנֵי", "הֶעֱלֵימוֹת", "חַיָיב"]) ∧
    (sacrificesOwed 2 = 2 ∧ sacrificesOwed n = n) := by
  refine ⟨by decide, ?_⟩
  unfold sacrificesOwed
  omega

end Talmud.OneOblivionAcrossTheAppointment
