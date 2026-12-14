import VerifiedTalmud.Catalog
/-! 3:9:20. Count the two-word expression in the teaching attributed to Rabbi Ishmael. The first court reference precedes the repeated key term. The source and target references follow it. -/
namespace Talmud.IshmaelCourtAnalogy
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "וְנָשָׂא", "עֲוֹנוֹ.", "קָרְבָּן.", "מְנָן", "לֵיהּ", "בֵּית", "דִּין.", "יָלְפִין", "אֲגָדָה", "אֲגָדָה.", "מָה", "אֲגָדָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "בֵּית", "דִּין", "אַף", "כָּאן", "בֵּית", "דִּין."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 17).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["יִשְׁמָעֵאל."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 6).take 4 = ["מְנָן", "לֵיהּ", "בֵּית", "דִּין."] ∧
     (words.drop 19).take 4 = ["אַף", "כָּאן", "בֵּית", "דִּין."]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 3 = ["יָלְפִין", "אֲגָדָה", "אֲגָדָה."] ∧
     (words.drop 13).take 10 = ["מָה", "אֲגָדָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "בֵּית", "דִּין", "אַף", "כָּאן", "בֵּית", "דִּין."]) ∧
    ((hits.filter (· < 10)).length = 1 ∧ (hits.filter (· > 16)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IshmaelCourtAnalogy
