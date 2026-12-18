import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2:1:16–17. Rabbi Yaakov bar Idi lists the harm that followed two mistaken rulings; only the alternate report speaks of deaths. The first flag marks reciting a blessing, the second looking. The leniency holds for blessing only. Shmuel adds in the same paragraph that a woman’s voice is nakedness. -/
namespace Talmud.LookingAndBlessing
open Catalog

def paragraph16 : List String := ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "עַל", "הָרִאשׁוֹנִים", "נֶאֱכַל", "בְּשַׂר", "חֲזִיר.", "וְעַל", "הַשְּׁנִיִּים", "יָצְאָת", "אִשָּׁה", "מִבֵּיתָהּ.", "וְיֵשׁ", "אוֹמְרִים", "שֶׁנֶּהֶרְגּוּ", "עָלֶיהָ", "שָׁלֹשׁ", "נְפָשׁוֹת."]
def paragraph17 : List String := ["הָדָא", "אָמְרָה", "עֲגָבוֹת", "אֵין", "בָּהֶן", "מִשּׁוּם", "עֶרְוָה.", "הָדָא", "דְאַתְּ", "אָמַר", "לִבְרָכָה", "אֲבָל", "לְהַבִּיט", "אֲפִילוּ", "כָּל", "שֶׁהוּא", "אָסוּר.", "כְּהָדָא", "דְתַנֵּי", "הַמִּסְתַּכֵּל", "בַּעֲקֵיבָהּ", "שֶׁלְּאִשָּׁה", "כְּמִסְתַּכֵּל", "בְּבֵית", "הָרֶחֶם.", "וְהַמִּסְתַּכֵּל", "בְּבֵית", "הָרֶחֶם", "כִּילּוּ", "בָּא", "עָלֶיהָ.", "שְׁמוּאֵל", "אָמַר", "קוֹל", "בְּאִשָּׁה", "עֶרְוָה", "מַה", "טַעַם", "וְהָיָה", "מִקּוֹל", "זְנוּתָהּ", "וַתֶּחֱנַף", "הָאָרֶץ", "וְגוֹ׳."]

def words : List String := paragraph16 ++ paragraph17
abbrev livesLost (alternateReport : Bool) : Nat := if alternateReport then 3 else 0
abbrev allowed (forBlessing looking : Bool) := forBlessing && !looking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((words.drop 0).take 5 = ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 52).take 3 = ["שְׁמוּאֵל", "אָמַר", "קוֹל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((paragraph17.drop 38).take 3 = ["וְהָיָה", "מִקּוֹל", "זְנוּתָהּ"]) else
  false

theorem textualCase  :
    (participant «jeremiah» = true) ∧
    ((inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 5 = ["וְיֵשׁ", "אוֹמְרִים", "שֶׁנֶּהֶרְגּוּ", "עָלֶיהָ", "שָׁלֹשׁ"]) ∧
    (livesLost true = 3 ∧ livesLost false < livesLost true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b l : Bool) :
    (participant «jeremiah» = true) ∧
    ((inPassage «rabbi-yaakov-b-idi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 9 = ["הָדָא", "דְאַתְּ", "אָמַר", "לִבְרָכָה", "אֲבָל", "לְהַבִּיט", "אֲפִילוּ", "כָּל", "שֶׁהוּא"]) ∧
    (allowed b l = true ↔ (b = true ∧ l = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

end Talmud.LookingAndBlessing
