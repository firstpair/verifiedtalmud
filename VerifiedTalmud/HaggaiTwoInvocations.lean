import VerifiedTalmud.Catalog
/-! 3:7:5. The two pleas have the same first word. Their next words differ even after removal of points and punctuation. Both clauses use two words for the plea. The first ends immediately before the second introduction and the second ends the passage. -/
namespace Talmud.HaggaiTwoInvocations
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חַגַּיי.", "בָּרִאשׁוֹנָה", "הוּא", "אוֹמֵר.", "אָנָּא", "הָשֵּׁם.", "וּבַשְּׁנִיָיה", "הוּא", "אוֹמֵר.", "אָנָּא", "בַשֵּׁם."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 6).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 1).take 2 = ["רִבִּי", "חַגַּיי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 3).take 5 = ["בָּרִאשׁוֹנָה", "הוּא", "אוֹמֵר.", "אָנָּא", "הָשֵּׁם."] ∧
     (words.drop 8).take 5 = ["וּבַשְּׁנִיָיה", "הוּא", "אוֹמֵר.", "אָנָּא", "בַשֵּׁם."]) ∧
    (hits.length = 2 ∧ letters (words[hits.headD 0 + 1]?.getD "") ≠ letters (words[hits.getLast?.getD 0 + 1]?.getD "")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 6).take 2 = ["אָנָּא", "הָשֵּׁם."] ∧
     (words.drop 11).take 2 = ["אָנָּא", "בַשֵּׁם."]) ∧
    (hits.headD 0 + 2 = 8 ∧ hits.getLast?.getD 0 + 2 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaggaiTwoInvocations
