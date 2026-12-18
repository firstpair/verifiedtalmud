import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 1:3:22. Compare the twelve-word rule at the beginning and end, ignoring punctuation. The two starting points are separated by more than the length of the clause. Locate the exception in the reply and the exception attached to the repeated teaching. The first lies between the two statements, the last follows both. -/
namespace Talmud.YohananAndTheRepeatedDesignation
open Catalog

def words : List String := ["וְתַנִּי", "וְכוּלָּן", "שֶׁקָּרָא", "שֵׁם", "לִתְרוּמַת", "מַעֲשֵׂר", "אוֹ", "לְמַעֲשֵׂר", "שֵׁנִי", "שֶׁלָּהֶן", "מַה", "שֶׁעָשָׂה", "עָשׂוּי.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "הוֹשַׁעְיָא", "מְתוּקָּנִין", "וְאַתְּ", "אֲמַר", "הָכֵן.", "מִפְּנֵי", "אֶחָד", "שֶׁאֵינוֹ", "מְתוּקָּן", "שֶׁאֵין", "אֵימַת", "קֳדָשִׁים", "עָלָיו.", "תַּנִּי", "וְכוּלָּן", "שֶׁקָּרָא", "שֵׁם", "לִתְרוּמַת", "מַעֲשֵׂר", "אוֹ", "לְמַעֲשֵׂר", "שֵׁנִי", "שֶׁלָּהֶן", "מַה", "שֶׁעָשָׂה", "עָשׂוּי", "מִפְּנֵי", "אֶחָד", "שֶׁאֵינוֹ", "מְתֻקָּן."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def clause := ((words.drop 1).take 12).map letters
def starts := (List.range words.length).filter fun i => ((words.drop i).take clause.length).map letters == clause

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 2 = ["דְּרִבִּי", "יוֹחָנָן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 20).take 2 = ["דְּרִבִּי", "הוֹשַׁעְיָא"]) else
  false

theorem textualCase  :
    (participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 5 = ["וְכוּלָּן", "שֶׁקָּרָא", "שֵׁם", "לִתְרוּמַת", "מַעֲשֵׂר"] ∧
     (words.drop 10).take 3 = ["מַה", "שֶׁעָשָׂה", "עָשׂוּי."] ∧
     (words.drop 47).take 4 = ["מִפְּנֵי", "אֶחָד", "שֶׁאֵינוֹ", "מְתֻקָּן."]) ∧
    (starts.length = 2 ∧ clause.length = 12 ∧ starts.Pairwise (fun a b => a+clause.length < b))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-oshaya» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "נִיחָא."] ∧
     (words.drop 30).take 4 = ["שֶׁאֵין", "אֵימַת", "קֳדָשִׁים", "עָלָיו."] ∧
     (words.drop 47).take 4 = ["מִפְּנֵי", "אֶחָד", "שֶׁאֵינוֹ", "מְתֻקָּן."]) ∧
    (let x := 26; let y := 47; starts.headD 0 + clause.length ≤ x ∧ x < starts.getLast?.getD 0 ∧ starts.getLast?.getD 0 + clause.length ≤ y)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTheRepeatedDesignation
