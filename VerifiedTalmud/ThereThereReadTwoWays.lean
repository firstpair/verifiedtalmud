import VerifiedTalmud.Catalog
/-! 9:2:3. The first flag selects the reading “away from doing it” (time), otherwise “away from its enclosure” (place); the second and third flags mark being outside the time of the act and outside the enclosure. Rebbi Abbahu reports in the name of Rebbi Joḥanan (rabbi-yochanan-b-napacha); Rebbi Joḥanan is the source and cites no one here. -/
namespace Talmud.ThereThereReadTwoWays
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "שְׁנֵיהֶן", "מִקְרָא", "אֶחָד", "הֵן", "דּוֹרְשִׁין.", "שָׁם", "שָׁם.", "חַד", "אָמַר", "חוץ", "לַעֲשִׂיָיתוֹ.", "וְחוֹרָנָה", "אָמַר.", "חוּץ", "לִמְחִיצָתוֹ."]

abbrev farAway (byTime outsideDoing outsideEnclosure : Bool) : Bool := if byTime then outsideDoing else outsideEnclosure
abbrev transmittedFrom (p : Person) : Option Person := if p = «rabbi-abahu» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (t d e : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 8 = ["חַד", "אָמַר", "חוץ", "לַעֲשִׂיָיתוֹ.", "וְחוֹרָנָה", "אָמַר.", "חוּץ", "לִמְחִיצָתוֹ."]) ∧
    (farAway t d e = true ↔ ((t = true ∧ d = true) ∨ (t = false ∧ e = true))) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 7 = ["שְׁנֵיהֶן", "מִקְרָא", "אֶחָד", "הֵן", "דּוֹרְשִׁין.", "שָׁם", "שָׁם."]) ∧
    (transmittedFrom «rabbi-abahu» = some «rabbi-yochanan-b-napacha» ∧ transmittedFrom «rabbi-yochanan-b-napacha» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThereThereReadTwoWays
