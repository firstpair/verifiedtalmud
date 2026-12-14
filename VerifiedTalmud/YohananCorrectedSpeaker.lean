import VerifiedTalmud.Catalog
/-! 4:8:3. In Rabbi Yohanan’s correction the name being replaced recurs before the first mention of Meir. Verify both occurrences of the new attribution, the second following the formula introducing support. -/
namespace Talmud.YohananCorrectedSpeaker
open Catalog

def words : List String := ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "לֹא", "יַחֲזִיר.", "וְאַתְּ", "אָמַר", "כֵּן.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "לֵית", "כָָּאן", "רִבִּי", "יְהוּדָה", "אֶלָּא", "רִבִּי", "מֵאִיר.", "וְתַנֵּי", "כֵן", "מִשּׁוּם", "רִבִּי", "מֵאִיר.", "אוֹמֵר", "לָהּ.", "שְׁתִיקוּתֵיךְ", "יָפָה", "מִדִּיבּוּרֵיךְ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 16).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יְהוּדָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-meir» then decide ((words.drop 17).take 1 = ["מֵאִיר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "לֹא", "יַחֲזִיר."] ∧
     (words.drop 11).take 7 = ["לֵית", "כָָּאן", "רִבִּי", "יְהוּדָה", "אֶלָּא", "רִבִּי", "מֵאִיר."]) ∧
    (((words.drop 0).take 3).take 2 = ((words.drop 13).take 3).take 2 ∧ 13 < 16) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 5 = ["וְתַנֵּי", "כֵן", "מִשּׁוּם", "רִבִּי", "מֵאִיר."] ∧
     (words.drop 25).take 3 = ["שְׁתִיקוּתֵיךְ", "יָפָה", "מִדִּיבּוּרֵיךְ."]) ∧
    (hits = [16, 20+1] ∧ 20 < 25) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananCorrectedSpeaker
