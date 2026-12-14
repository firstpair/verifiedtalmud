import VerifiedTalmud.Catalog
/-! 3:2:4. Measure 1 is a gulp, 2 enough to mix a cup. The anonymous view sets a gulp for both; Rabbi Yehuda sets the mixing of a cup for both. Rebbi Yose bar Bevin, who cites it, has no catalog entry. The tetarton is a quarter of a log, so a log holds four such cups. -/
namespace Talmud.MeasureOfAMixedCup
open Catalog

def words : List String := ["הַכּוּס", "מָזוּג", "בְּכַמָּה.", "אָמַר", "רִבִּי", "יוּסֵי", "בַּר", "בֵּיבִין", "מִשּׁוּם", "רִבִּי", "יוֹחָנָן.", "נִישְׁמְעִינָן", "מִן", "הָדָא.", "מַּיִם", "כְּדֵי", "גְמִיעָה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "הַכּוֹס.", "יִַין", "כְּדֵי", "גְמִיעָה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "הַכּוֹס.", "הָדָא", "אָמְרָה.", "מָזוּג", "כְּדֵי", "מְזִיגַת", "הַכּוֹס.", "כַּמָּה", "שִׁיעוּרָן", "שֶׁל", "כּוֹסוֹת.", "רִבִּי", "אָבוּן", "אָמַר.", "טֶוטְרַטין", "וּרְבִיעַ."]

abbrev required (yehudaView isWater : Bool) : Nat := if yehudaView then 2 else 1
abbrev cupsIn (logs : Nat) : Nat := 4 * logs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 3 = ["מִשּׁוּם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר."]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 42).take 3 = ["רִבִּי", "אָבוּן", "אָמַר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 14).take 3 = ["מַּיִם", "כְּדֵי", "גְמִיעָה."]) ∧
    (required false true = 1 ∧ required false false = 1 ∧ required true true = required true false ∧ required true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 45).take 2 = ["טֶוטְרַטין", "וּרְבִיעַ."]) ∧
    (l = 1 → cupsIn l = 4) := by
  refine ⟨by decide, ?_⟩
  unfold cupsIn
  omega

end Talmud.MeasureOfAMixedCup
