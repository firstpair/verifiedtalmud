import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6:9:7–8. In the story the snake leaves him and goes after the one who called out the warning. In the story the dog turns on the servant who rebuked it. -/
namespace Talmud.SnakeAndMadDogTurnAside
open Catalog

def paragraph7 : List String := ["חַד", "תַּלָמִיד", "מִן", "דְּבַר", "קַפָּרָא", "הֲוָה", "נְפִיק", "מִיקְטוֹעַ", "כִּיסִּין.", "חַמְתֵּיהּ", "חַד", "קַיָיט", "חִיוְיָא", "פֳרֵי", "בַתְרֵיהּ.", "אֲמַר", "לֵיהּ.", "חִיוְיָא", "פֳרֵי", "בַתְרָךְ.", "שָׁבְקֵיהּ", "וַאֲזַל", "לֵיהּ", "בַתְרֵיהּ.", "וְקָרָא", "עֲלוֹי", "וְאֶתֵּן", "אָדָם", "תַּחְתֶּיךָ."]
def paragraph8 : List String := ["גֶּרְמָנִיָּא", "עַבָדֵּיהּ", "דְּרִבִּי", "יוּדָה", "נְשִׂיָיא", "נְפַק.", "בָּעֵי", "מִילְוֵויהּ", "לְרִבִּי", "אִילָא.", "אֲתַא", "כֶּלֶב", "שׁוֹטֶה", "בָּעֵי", "אִיתְגָּרְיַיא", "בֵיהּ", "בְּרִבִּי", "אִילָא.", "גָּעַר", "בֵּיהּ", "גֶּרְמָנִי.", "שָׁבְקֵיהּ", "וַאֲזַל", "לֵיהּ", "בַתְרֵיהּ.", "וְקָרָא", "עֲלוֹי", "וְאֶתֵּן", "אָדָם", "תַּחְתֶּיךָ."]

def words : List String := paragraph7 ++ paragraph8
abbrev chasesStudent (warned : Bool) := !warned
abbrev attacksGuest (rebuked : Bool) := !rebuked

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 4).take 1 = ["קַפָּרָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 37).take 2 = ["לְרִבִּי", "אִילָא."]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((paragraph7.drop 26).take 3 = ["וְאֶתֵּן", "אָדָם", "תַּחְתֶּיךָ."]) else
  if p = «germania-of-yehudah-nesia» then decide ((paragraph8.drop 0).take 1 = ["גֶּרְמָנִיָּא"]) else
  if p = «judah-nesia-germania» then decide ((paragraph8.drop 2).take 3 = ["דְּרִבִּי", "יוּדָה", "נְשִׂיָיא"]) else
  false

theorem textualCase (w : Bool) :
    (participant «isaiah» = true ∧
     participant «germania-of-yehudah-nesia» = true ∧
     participant «judah-nesia-germania» = true) ∧
    ((inPassage «bar-kappara» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 17).take 3 = ["חִיוְיָא", "פֳרֵי", "בַתְרָךְ."]) ∧
    (chasesStudent w = false ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (participant «isaiah» = true ∧
     participant «germania-of-yehudah-nesia» = true ∧
     participant «judah-nesia-germania» = true) ∧
    ((inPassage «bar-kappara» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 47).take 3 = ["גָּעַר", "בֵּיהּ", "גֶּרְמָנִי."]) ∧
    (attacksGuest r = false ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SnakeAndMadDogTurnAside
