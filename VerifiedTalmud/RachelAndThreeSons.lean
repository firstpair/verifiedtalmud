import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6:9:5. Check the ordered list of sons in the second example separately from the preceding mention of Rachel. Count how many of the three names are immediately followed by the word meaning absent. Benjamin is followed by a different verb. -/
namespace Talmud.RachelAndThreeSons
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "חִיָיא.", "עָמַד", "עֶצֶם", "בִּגְרוֹנוֹ", "נוֹתֵן", "מֵאוֹתוֹ", "הַמִּין", "עַל", "רֹאשׁוֹ", "וְאֵין", "בּוֹ", "מִשֵּׁם", "דַּרְכֵי", "הָאֱמֹרִי.", "תַּנֵּי", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב.", "לֹא", "תְנַחֲשׁוּ", "וְלֹא", "תְעוֹנֵנוּ.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "נַחַשׁ", "יֵשׁ", "סֵימָן.", "וּבִלְבַד", "לְאַחַר", "שְׁלשָׁה", "סֵימָנִין.", "כְּגוֹן", "וַאֲנִי", "בְּבוֹאִי", "מִפַּדָּן", "מֵתָה", "עָלַי", "רָחֵל.", "יוֹסֵף", "אֵינֶנּוּ", "וְשִׁמְעוֹן", "אֵינֶנּוּ", "וְאֶת", "בִּנְיָמִן", "תִּקָּחוּ", "וגו׳."]

def sonPositions := [43,45,48]

def inPassage (p : Person) : Bool :=
  if p = «rachel» then decide ((words.drop 42).take 1 = ["רָחֵל."]) else
  if p = «joseph» then decide ((words.drop 43).take 1 = ["יוֹסֵף"]) else
  if p = «simeon» then decide ((words.drop 45).take 1 = ["וְשִׁמְעוֹן"]) else
  if p = «benjamin» then decide ((words.drop 48).take 1 = ["בִּנְיָמִן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["רִבִּי", "חִיָיא."]) else
  if p = «eliezer-ben-yaakov-signs» then decide ((words.drop 17).take 4 = ["רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב."]) else
  if p = «jacob» then decide ((words.drop 37).take 3 = ["וַאֲנִי", "בְּבוֹאִי", "מִפַּדָּן"]) else
  false

theorem textualCase  :
    (participant «rabbi-chiyya» = true ∧
     participant «eliezer-ben-yaakov-signs» = true ∧
     participant «jacob» = true) ∧
    ((inPassage «rachel» = true ∧
     inPassage «joseph» = true ∧
     inPassage «simeon» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 40).take 3 = ["מֵתָה", "עָלַי", "רָחֵל."] ∧
     (words.drop 43).take 7 = ["יוֹסֵף", "אֵינֶנּוּ", "וְשִׁמְעוֹן", "אֵינֶנּוּ", "וְאֶת", "בִּנְיָמִן", "תִּקָּחוּ"]) ∧
    (sonPositions.length = 3 ∧ sonPositions.all (fun i => 42 < i) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-chiyya» = true ∧
     participant «eliezer-ben-yaakov-signs» = true ∧
     participant «jacob» = true) ∧
    ((inPassage «rachel» = true ∧
     inPassage «joseph» = true ∧
     inPassage «simeon» = true ∧
     inPassage «benjamin» = true ∧
     (words.drop 43).take 4 = ["יוֹסֵף", "אֵינֶנּוּ", "וְשִׁמְעוֹן", "אֵינֶנּוּ"] ∧
     (words.drop 47).take 3 = ["וְאֶת", "בִּנְיָמִן", "תִּקָּחוּ"]) ∧
    ((sonPositions.filter (fun i => words[i+1]? == words[44]?)).length = 2 ∧ words[48+1]? ≠ words[44]?)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RachelAndThreeSons
