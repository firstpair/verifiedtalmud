import VerifiedTalmud.Catalog
/-! 4:2:1–2. He said “I am a nazir, and you?” and she said amen: he may dissolve hers, and his falls away. The first flag marks her vow still standing, the second a vow made conditional on hers. Rebbi Abbahu in the name of Rebbi Joḥanan: he made his vow conditional on hers, saying “on condition that you”. The function maps the transmitter to his source. -/
namespace Talmud.ConditionalOnHerAmen
open Catalog

def paragraph1 : List String := ["משנה:", "הֲרֵינִי", "נָזִיר", "וְאַתְּ", "וְאָמְרָה", "אָמֵן", "מֵפֵר", "אֶת", "שֶׁלָּהּ", "וְשֶׁלּוֹ", "בָטֵל.", "הֲרֵינִי", "נְזִירָה", "וְאַתָּה", "וְאָמַר", "אָמֵן", "אֵינוֹ", "יָכוֹל", "לְהָפֵר."]
def paragraph2 : List String := ["הלכה:", "הוּתְּרָה", "הִיא", "הוּתַּר", "הוּא.", "הוּתַּר", "הוּא", "לֹא", "הוּתְּרָה", "הִיא.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מִפְּנֵי", "שֶׁהוּא", "כְתוֹלֶה", "נִדְרוֹ", "בָהּ.", "בְּאוֹמֵר", "עַל", "מְנָת", "וְאַתְּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev hisVowStands (hersStands conditional : Bool) : Bool := !conditional || hersStands
abbrev citedFrom (p : Person) : Person := if p = «rabbi-abahu» then «rabbi-yochanan-b-napacha» else p

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 29).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["מֵפֵר", "אֶת", "שֶׁלָּהּ", "וְשֶׁלּוֹ", "בָטֵל."]) ∧
    (hisVowStands false true = false ∧ hisVowStands h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 4 = ["בְּאוֹמֵר", "עַל", "מְנָת", "וְאַתְּ."]) ∧
    (citedFrom «rabbi-abahu» = «rabbi-yochanan-b-napacha» ∧ hisVowStands false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConditionalOnHerAmen
