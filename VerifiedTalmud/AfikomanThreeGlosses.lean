import VerifiedTalmud.Catalog
/-! 10:6:3–4. The flag marks wine drunk within the meal. Count the explanation reported by Rabbi Simon, Rabbi Yoḥanan’s and Shmuel’s as one each. Rabbi Simon’s source, Rabbi Inyanei bar Sisai, has no catalog entry. -/
namespace Talmud.AfikomanThreeGlosses
open Catalog

def paragraph3 : List String := ["לָמָּה.", "בִּשְׁבִיל", "שֶׁלֹּא", "יִשְׁתַּכֵּר.", "כְּבָר", "מְשׁוּכָּר", "הוּא.", "מַה", "בֵין", "יַיִן", "שֶׁבְּתוֹךְ", "הַמָּזוֹן", "מַה", "בֵין", "יַיִן", "שֶׁלָּאַחַר", "הַמָּזוֹן.", "יַיִן", "שֶׁלָּאַחַר", "הַמָּזוֹן", "מְשַׁכֵּר.", "שֶׁבְּתוֹךְ", "הַמָּזוֹן", "אֵינוֹ", "מְשַׁכֵּר."]
def paragraph4 : List String := ["רִבִּי", "סִימוֹן", "בְשֵׁם", "רִבִּי", "אִינַיְינִי", "בַּר", "סִיסַיי.", "מִינֵי", "זֶמֶר.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מִינֵי", "מְתִיקָה.", "שְׁמוּאֵל", "אָמַר.", "כְּגוֹן", "עַרְדִּילֵי", "וְגוֹזָלַיָּא", "דַחֲנַנְיָה", "בַּר", "שִׁילַת."]

def words : List String := paragraph3 ++ paragraph4
abbrev intoxicates (withinMeal : Bool) := !withinMeal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 26).take 1 = ["סִימוֹן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוֹחָנָן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 39).take 1 = ["שְׁמוּאֵל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 4 = ["יַיִן", "שֶׁלָּאַחַר", "הַמָּזוֹן", "מְשַׁכֵּר."]) ∧
    (intoxicates w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 2 = ["מִינֵי", "זֶמֶר."] ∧
     (words.drop 37).take 2 = ["מִינֵי", "מְתִיקָה."]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AfikomanThreeGlosses
