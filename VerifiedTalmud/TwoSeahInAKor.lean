import VerifiedTalmud.Catalog
/-! 2:8:2. Rabbi Ilai is taken as the tanna who studied under Rabbi Eliezer; Rabbi Abbahu reports in the name of the amora Rabbi Elazar. A kor is thirty se’a. -/
namespace Talmud.TwoSeahInAKor
open Catalog

def words : List String := ["הלכה:", "פיס׳.", "אָמַר", "רִבִּי", "אִלְעַאי", "שָׁמַעְתִּי", "מֵרִבִּי", "לִיעֶזֶר.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר.", "בְּמִתְלַקֶּטֶת", "סְאָתַיִם", "מִבֵּית", "כּוֹר", "הִיא", "מַתְנִיתָא."]

abbrev heardFrom (p : Person) : Option Person := if p = «rabbi-ilai-(i)» then some «rabbi-eliezer-b-hyrcanus» else if p = «rabbi-abahu» then some «rabbi-elazar-b-pedat» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 3).take 2 = ["רִבִּי", "אִלְעַאי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["מֵרִבִּי", "לִיעֶזֶר."]) else
  if p = «rabbi-abahu» then decide ((words.drop 8).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 3 = ["בְשֵׁם", "רִבִּי", "אֶלְעָזָר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 6 = ["אָמַר", "רִבִּי", "אִלְעַאי", "שָׁמַעְתִּי", "מֵרִבִּי", "לִיעֶזֶר."]) ∧
    (heardFrom «rabbi-ilai-(i)» = some «rabbi-eliezer-b-hyrcanus» ∧ heardFrom «rabbi-abahu» = some «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (kor patch : Nat) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 6 = ["בְּמִתְלַקֶּטֶת", "סְאָתַיִם", "מִבֵּית", "כּוֹר", "הִיא", "מַתְנִיתָא."]) ∧
    (kor = 30 → patch = 2 → patch * 15 = kor) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoSeahInAKor
