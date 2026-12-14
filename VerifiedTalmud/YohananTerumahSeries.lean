import VerifiedTalmud.Catalog
/-! 7:1:11. Count repetitions of the opening description before the distinction attributed to Yohanan and Resh Lakish. Check the three starts and the word offset at which the single-object interpretation is introduced. -/
namespace Talmud.YohananTerumahSeries
open Catalog

def words : List String := ["שׁוֹגֵג", "בִּתְרוּמָה", "וְמֵזִיד", "בְּחָמֵץ.", "שׁוֹגֵג", "בִּתְרוּמָה", "וּמֵזִיד", "בְּנָזִיר.", "שׁוֹגֵג", "בִּתְרוּמָה", "וְמֵזִיד", "בְּיוֹם", "הַכִּיפּוּרִים.", "אִין", "נִיפְתְּרִינָהּ", "בִּשְׁנֵי", "דְבָרִים", "נִיחָא.", "אִין", "נִיפְתְּרִינָהּ", "בְּדָבָר", "אֶחָד", "מַחְלוֹקֶת", "רִבִּי", "יוֹחָנָן", "וְרֵישׁ", "לָקִישׁ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 0).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 1 = ["לָקִישׁ."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["שׁוֹגֵג", "בִּתְרוּמָה", "וְמֵזִיד", "בְּחָמֵץ."] ∧
     (words.drop 4).take 4 = ["שׁוֹגֵג", "בִּתְרוּמָה", "וּמֵזִיד", "בְּנָזִיר."] ∧
     (words.drop 8).take 5 = ["שׁוֹגֵג", "בִּתְרוּמָה", "וְמֵזִיד", "בְּיוֹם", "הַכִּיפּוּרִים."]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 9 = ["אִין", "נִיפְתְּרִינָהּ", "בְּדָבָר", "אֶחָד", "מַחְלוֹקֶת", "רִבִּי", "יוֹחָנָן", "וְרֵישׁ", "לָקִישׁ."]) ∧
    (hits = [0,4,8] ∧ 8 < 18) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananTerumahSeries
