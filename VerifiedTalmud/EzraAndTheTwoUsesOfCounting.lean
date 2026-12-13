import VerifiedTalmud.Catalog
/-! 5:1:5. Compare the consonants of the stand-alone word sofer across the question and the paired clauses. There are exactly three occurrences after the title. The definite form in the title has an extra initial letter. The two parallel clauses share the same pair of words immediately before the object. Their concluding words differ, marking Torah and the teachings of the Sages respectively. -/
namespace Talmud.EzraAndTheTwoUsesOfCounting
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אָחָא.", "כְּתִיב", "לְעֶזְרָא", "הַכֹּהֵן", "הַסּוֹפֵר.", "מַה", "תַלְמוּד", "לוֹמַר", "סוֹפֵר.", "אֶלָּא", "כְשֵׁם", "שֶׁהָיָה", "סוֹפֵר", "בְּדִבְרֵי", "תוֹרָה", "כָּךְ", "הָיָה", "סוֹפֵר", "בְּדִבְרֵי", "חֲכָמִים."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def forms := (List.range words.length).filter fun i => (words[i]?.map letters) == (words[10]?.map letters)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 1).take 2 = ["רִבִּי", "אָחָא."]) else
  if p = «ezra» then decide ((words.drop 4).take 1 = ["לְעֶזְרָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 4).take 3 = ["לְעֶזְרָא", "הַכֹּהֵן", "הַסּוֹפֵר."] ∧
     (words.drop 7).take 4 = ["מַה", "תַלְמוּד", "לוֹמַר", "סוֹפֵר."] ∧
     (words.drop 14).take 3 = ["סוֹפֵר", "בְּדִבְרֵי", "תוֹרָה"] ∧
     (words.drop 19).take 3 = ["סוֹפֵר", "בְּדִבְרֵי", "חֲכָמִים."]) ∧
    (forms = [10, 14, 19] ∧ (letters (words[6]?.getD "")).tail = letters (words[10]?.getD "")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «ezra» = true ∧
     (words.drop 12).take 10 = ["כְשֵׁם", "שֶׁהָיָה", "סוֹפֵר", "בְּדִבְרֵי", "תוֹרָה", "כָּךְ", "הָיָה", "סוֹפֵר", "בְּדִבְרֵי", "חֲכָמִים."]) ∧
    (let a := 14; let b := 19; (words.drop a).take 2 = (words.drop b).take 2 ∧ words[a+2]? ≠ words[b+2]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EzraAndTheTwoUsesOfCounting
