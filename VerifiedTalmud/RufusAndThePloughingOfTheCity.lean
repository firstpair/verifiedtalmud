import VerifiedTalmud.Catalog
/-! 4:5:24. The initial passive formulation names the city without specifying an agent. The gloss names Rufus and the Temple. The parallel account of the ploughing in Bavli Taanit 29a supplies the fuller catalog name Turnus Rufus. -/
namespace Talmud.RufusAndThePloughingOfTheCity
open Catalog

def words : List String := ["וְנֶחְרְשָׁה", "הָעִיר.", "חָרַשׁ", "רוּפוּס", "שְׁחִיק", "עֲצָמוֹת", "אֶת", "הַהֵיכָל."]

abbrev event438 := words.take 2
abbrev gloss438 := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «turnus-rufus» then decide ((words.drop 3).take 1 = ["רוּפוּס"]) else
  false

theorem textualCase  :
    (inPassage «turnus-rufus» = true ∧
     (words.drop 0).take 2 = ["וְנֶחְרְשָׁה", "הָעִיר."]) ∧
    (event438 = ["וְנֶחְרְשָׁה","הָעִיר."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «turnus-rufus» = true ∧
     (words.drop 2).take 6 = ["חָרַשׁ", "רוּפוּס", "שְׁחִיק", "עֲצָמוֹת", "אֶת", "הַהֵיכָל."]) ∧
    (gloss438.take 2 = ["חָרַשׁ","רוּפוּס"] ∧ gloss438.getLast? = some "הַהֵיכָל.") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RufusAndThePloughingOfTheCity
