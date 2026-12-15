import VerifiedTalmud.Catalog
/-! 8:6:6–7. Of three cases he agreed in two and not in one, the rebellious elder. Rebbi Jehudah ben Bathyra is left unnamed because the catalog has two entries for him. “Bring me my husband and I shall drink”: the ordeal needs the husband, alive and present; the flags mark both. -/
namespace Talmud.RebelliousElderAtNisibis
open Catalog

def paragraph6 : List String := ["וּכְשֶׁבָּאתִי", "אֶצֶל", "רִבִּי", "יְהוּדָה", "בֶּן", "בָּתֵירָה", "לִנְצִיבִין", "עַל", "שְׁנַיִם", "הוֹדָה", "לִי", "וְעַל", "אֶחָד", "לֹא", "הוֹדָה", "לִי.", "עַל", "זָקֵן", "מַמְרֵא", "לֹא", "הוֹדָה", "לִי", "כְּדֵי", "שֶׁלֹּא", "יִרְבּוּ", "מַחֲלוֹקוֹת", "בְּיִשְׂרָאֵל."]
def paragraph7 : List String := ["מַה", "טַעֲמוֹן", "דְּבֵית", "שַׁמַּי.", "הָבֵא", "לִי", "בַעֲלִי", "וַאֲנִי", "שׁוֹתָה.", "מַה", "טַעֲמוֹן", "דְּבֵית", "הִלֵּל.", "הוֹאִיל", "וְאֵין", "כָּאן", "בַּעַל", "לְהַשְׁקוֹתָהּ", "הֶחֱזִירָתָהּ", "הַתּוֹרָה", "לִסְפֵיקָה", "וּסְפֵיקָה", "לִסְפֵיקָה.", "וּסְפֵיקָה", "לְחוּדֵיהּ."]

def words : List String := paragraph6 ++ paragraph7
abbrev agreedCases (total disagreed : Nat) : Nat := total - disagreed
abbrev shammaiDrinks (husbandPresent husbandAlive : Bool) : Bool := husbandPresent && husbandAlive

theorem textualCase (n : Nat) :
    ((words.drop 7).take 6 = ["עַל", "שְׁנַיִם", "הוֹדָה", "לִי", "וְעַל", "אֶחָד"]) ∧
    (agreedCases 3 1 = 2 ∧ agreedCases n 0 = n) := by
  refine ⟨by decide, ?_⟩
  unfold agreedCases
  omega

theorem consequence (a h : Bool) :
    ((words.drop 31).take 4 = ["הָבֵא", "לִי", "בַעֲלִי", "וַאֲנִי"]) ∧
    (shammaiDrinks true true = true ∧ shammaiDrinks false a = false ∧ shammaiDrinks h false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

end Talmud.RebelliousElderAtNisibis
