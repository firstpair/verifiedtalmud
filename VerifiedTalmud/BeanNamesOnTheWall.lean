import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 1:1:7–8. Count the six words of the list as two groups of three. The assignment of each gloss to a species is not modeled. The flags record delighting the heart and moving the bowels. The etymology joins both. -/
namespace Talmud.BeanNamesOnTheWall
open Catalog

def paragraph7 : List String := ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "חִיָיא", "בַּר", "וָוא", "אַשְׁכְּחוֹן", "כְּתִיב", "עַל", "פִּינְקַסֵּיהּ", "דְּרִבִּי", "הִלֵּל", "בֵּירִבִּי", "אָלֵס", "רִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "חִיָיא", "בַּר", "וָוא", "אַשְׁכְּחוֹן", "כְּתִיב", "עַל", "כּוֹתְלָא", "דְּרִבִּי", "הִלֵּל", "בֵּירִבִּי", "אָלֵס.", "פּיֹלָה", "פִּישׂוֹנה", "גִילְבּוּנָה", "מילותה", "סרפוונה", "פְּסִילָתָה."]
def paragraph8 : List String := ["כֵּינִי", "מַתְנִיתָא", "הַלָּבָן", "וְהַשְּׁעוּעִית.", "אָמַר", "רִבִּי", "יוֹנָה", "לָמָּה", "נִקְרָא", "שְׁמָהּ", "שְׁעוּעִית", "שֶׁהִיא", "מְשַׁעֲשָׁעַת", "אֶת", "הַלֵּב", "וּמְהַלֶּכֶת", "אֶת", "בְּנֵי", "מֵיעַיִם."]

def words : List String := paragraph7 ++ paragraph8
abbrev fitsName (delights loosens : Bool) := delights && loosens

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 16).take 1 = ["יוֹנָה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 4).take 3 = ["חִיָיא", "בַּר", "וָוא"]) else
  if p = «rabbi-hillel-b-rabbi-valles» then decide ((words.drop 12).take 3 = ["הִלֵּל", "בֵּירִבִּי", "אָלֵס"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((paragraph7.drop 0).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 30).take 6 = ["פּיֹלָה", "פִּישׂוֹנה", "גִילְבּוּנָה", "מילותה", "סרפוונה", "פְּסִילָתָה."]) ∧
    (a = 3 → b = 3 → a + b = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 47).take 8 = ["שֶׁהִיא", "מְשַׁעֲשָׁעַת", "אֶת", "הַלֵּב", "וּמְהַלֶּכֶת", "אֶת", "בְּנֵי", "מֵיעַיִם."]) ∧
    (fitsName a b = true ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BeanNamesOnTheWall
