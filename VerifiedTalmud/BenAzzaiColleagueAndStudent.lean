import VerifiedTalmud.Catalog
/-! 9:9:2. Record the relation in the direction stated. Both standings hold together. -/
namespace Talmud.BenAzzaiColleagueAndStudent
open Catalog

def words : List String := ["הלכה:", "נָפַל", "הַבַּיִת", "עָלָיו", "וְעַל", "אָבִיו", "כול׳.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "זֹאת", "אוֹמֶרֶת", "שֶׁבֶּן", "עַזַּאי", "חָבֵר", "וְתַלְמִיד", "לְרִבִּי", "עֲקִיבָה."]

abbrev colleagueStudentOf (p : Person) : Option Person := if p = «shimon-b-azzai» then some «rabbi-akiva» else none
abbrev colleagueStudent (colleague student : Bool) := colleague && student

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 8).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «shimon-b-azzai» then decide ((words.drop 15).take 2 = ["שֶׁבֶּן", "עַזַּאי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 19).take 2 = ["לְרִבִּי", "עֲקִיבָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 6 = ["שֶׁבֶּן", "עַזַּאי", "חָבֵר", "וְתַלְמִיד", "לְרִבִּי", "עֲקִיבָה."]) ∧
    (colleagueStudentOf «shimon-b-azzai» = some «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c s : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 2 = ["חָבֵר", "וְתַלְמִיד"]) ∧
    (colleagueStudent c s = true ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.BenAzzaiColleagueAndStudent
