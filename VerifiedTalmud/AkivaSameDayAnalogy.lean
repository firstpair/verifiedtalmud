import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:3:12. Two citations introduce the comparison. Two further instances apply it before the closing reference to Rabbi Akiva. The opening pair and the application both put work first and affliction second. The words introducing the subject differ between the pairs. -/
namespace Talmud.AkivaSameDayAnalogy
open Catalog

def words : List String := ["תַּנֵּי.", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקב", "אוֹמֵר.", "נֶאֱמַר", "בְּעֶצֶם", "הַיּוֹם", "הַזֶּה", "בִּמְלָאכָה.", "וְנֶאֱמַר", "בְּעֶצֶם", "הַיּוֹם", "הַזֶּה", "בְּעִינּוּי.", "מַה", "בְּעֶצֶם", "הַיּוֹם", "הַזֶּה", "שֶׁנֶּאֱמַר", "בִּמְלָאכָה", "לֹא", "חִלַּקְתָּה", "בוֹ", "בֵּין", "יוֹם", "לַלַּיְלָה.", "בֵּין", "עוֹנֵשׁ", "לָאַזְהָרָה.", "אַף", "בְּעֶצֶם", "הַיּוֹם", "הַזֶּה", "שֶׁנֶּאֱמַר", "בְּעִינּוּי", "לֹא", "נַחֲלוֹק", "בּוֹ", "בֵּין", "יוֹם", "לַלַּיְלָה", "בֵּין", "עוֹנֵשׁ", "לָאַזְהָרָה.", "עַד", "כְדוֹן", "כְּרִבִּי", "עֲקִיבָה."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 7).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 49).take 1 = ["עֲקִיבָה."]) else
  false


def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-same-day» then decide ((words.drop 1).take 4 = ["רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקב"]) else
  false

theorem textualCase  :
    (participant «eliezer-ben-yaakov-same-day» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 5 = ["נֶאֱמַר", "בְּעֶצֶם", "הַיּוֹם", "הַזֶּה", "בִּמְלָאכָה."] ∧
     (words.drop 11).take 5 = ["וְנֶאֱמַר", "בְּעֶצֶם", "הַיּוֹם", "הַזֶּה", "בְּעִינּוּי."] ∧
     (words.drop 46).take 4 = ["עַד", "כְדוֹן", "כְּרִבִּי", "עֲקִיבָה."]) ∧
    (hits.length = 4 ∧ hits.getLast?.getD 0 < 46)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «eliezer-ben-yaakov-same-day» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 6 = ["מַה", "בְּעֶצֶם", "הַיּוֹם", "הַזֶּה", "שֶׁנֶּאֱמַר", "בִּמְלָאכָה"] ∧
     (words.drop 31).take 6 = ["אַף", "בְּעֶצֶם", "הַיּוֹם", "הַזֶּה", "שֶׁנֶּאֱמַר", "בְּעִינּוּי"]) ∧
    (hits = [7, 12, 17, 32])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaSameDayAnalogy
