import VerifiedTalmud.Catalog
/-! 6:1:12. Rabbi Simon and Rabbi Abbahu read “Judah took Gaza with its territory, Ashkelon with its territory”: Gaza, Ashkelon, and then the brook of Egypt. Once Gaza and Ashkelon are included by the verse, the brook of Egypt follows. -/
namespace Talmud.GazaAshkelonAndTheBrook
open Catalog

def words : List String := ["רִבִּי", "סִימוֹן", "וְרִבִּי", "אַבָּהוּ", "הֲווֹן", "יְתִיבִין.", "אָמַר", "הָא", "כְתִיב", "וַיִּלְכֹּד", "יְהוּדָה", "אֶת", "עַזָּה", "וְאֶת", "גְּבוּלָהּ.", "לֵיתֵי", "עַזָּה.", "אֶת", "אַשְּׁקְלוֹן", "אֶת", "גְּבוּלָהּ.", "לֵיתֵי", "אַשְּׁקְלוֹן.", "מֵעַתָּה", "הָהֵן", "נַחַל", "מִצְרַיִם.", "לֵיתֵי", "נַחַל", "מִצְרַיִם."]

abbrev included (g a b : Bool) : Nat := (if g then 1 else 0) + (if a then 1 else 0) + (if b then 1 else 0)
abbrev includeBrook (gazaIn ashkelonIn : Bool) := gazaIn && ashkelonIn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 0).take 3 = ["רִבִּי", "סִימוֹן", "וְרִבִּי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 2).take 3 = ["וְרִבִּי", "אַבָּהוּ", "הֲווֹן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 6 = ["וַיִּלְכֹּד", "יְהוּדָה", "אֶת", "עַזָּה", "וְאֶת", "גְּבוּלָהּ."]) ∧
    (included true true true = 3 ∧ included true true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 23).take 4 = ["מֵעַתָּה", "הָהֵן", "נַחַל", "מִצְרַיִם."]) ∧
    (includeBrook true true = true ∧ includeBrook false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GazaAshkelonAndTheBrook
