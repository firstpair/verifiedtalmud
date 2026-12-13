import VerifiedTalmud.Catalog
/-! 1:11:4. The plural in the heading is excluded. Count the singular introductions to the individual items. Four two-word entries fill the space between the repeated clauses. -/
namespace Talmud.RavFourFireEnumeration
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "אַרְבַּע", "מְדוּרוֹת", "כָּל", "שֶׁהֵן.", "מְדוּרַת", "הַגֶּפֶת", "מְדוּרַת", "הַזֶּבֶל", "מְדוּרַת", "הַחֵלֶב", "מְדוּרַת", "גַּלְעִינִים", "כָּל", "שֶׁהֵן."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 10).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 1 = ["יְהוּדָה"]) else
  if p = «rav» then decide ((words.drop 5).take 1 = ["רַב."]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["אַרְבַּע", "מְדוּרוֹת", "כָּל", "שֶׁהֵן."] ∧
     (words.drop 10).take 2 = ["מְדוּרַת", "הַגֶּפֶת"] ∧
     (words.drop 16).take 2 = ["מְדוּרַת", "גַּלְעִינִים"]) ∧
    (hits.length = 4 ∧ hits = [10, 12, 14, 16]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 4 = ["מְדוּרַת", "הַגֶּפֶת", "מְדוּרַת", "הַזֶּבֶל"] ∧
     (words.drop 14).take 6 = ["מְדוּרַת", "הַחֵלֶב", "מְדוּרַת", "גַּלְעִינִים", "כָּל", "שֶׁהֵן."]) ∧
    (hits.getLast?.getD 0 = hits.headD 0 + 6 ∧ hits.headD 0 + 8 + 2 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavFourFireEnumeration
