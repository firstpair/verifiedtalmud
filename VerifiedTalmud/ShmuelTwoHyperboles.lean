import VerifiedTalmud.Catalog
/-! 8:2:4. One formula closes each report. No common unit of measure is assumed. Each four-word attribution immediately precedes its own occurrence of the formula. -/
namespace Talmud.ShmuelTwoHyperboles
open Catalog

def words : List String := ["(תַּנֵּי.)", "בִּשְּׁמוֹנִים", "וּשְׁתַּים", "רִיבּוֹא", "הָיְתָה", "נַעֲשֵׂית.", "רִבִּי", "יִצְחָק", "בַּר", "בִּסְנָא", "בְשֵׁם", "שְׁמוּאֵל.", "גְּזוּמָא.", "תַּמָּן", "תַּנִּינָן.", "פְּעָמִים", "עָלָיו", "כִּשְׁלשׁ", "מֵאוֹת", "כּוֹר.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "שְׁמוּאֵל.", "גְּזוּמָא."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 10).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 1 = ["שְׁמוּאֵל."]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 3 = ["בִּשְּׁמוֹנִים", "וּשְׁתַּים", "רִיבּוֹא"] ∧
     (words.drop 17).take 3 = ["כִּשְׁלשׁ", "מֵאוֹת", "כּוֹר."] ∧
     (words.drop 10).take 3 = ["בְשֵׁם", "שְׁמוּאֵל.", "גְּזוּמָא."]) ∧
    (hits.length = 2 ∧ 1 < hits.headD 0 ∧ hits.headD 0 < 17 ∧ 17 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "בִּסְנָא"] ∧
     (words.drop 20).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) ∧
    (hits.headD 0 = 6 + 4 ∧ hits.getLast?.getD 0 = 20 + 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelTwoHyperboles
