import VerifiedTalmud.Catalog
/-! 6:4:2. In the proposed analogy require both treatment as land and the stated understanding of the parties. Holding that understanding fixed, changing the classification affects the conclusion exactly if the understanding is present. The closing six words share the same Hebrew letters. The first word differs in its pointing, while the other five agree exactly. Compare the Hebrew wording of the two conclusions independently of the classification proposed for olives. -/
namespace Talmud.YehudahAndTheOlivesAsLand
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "יוּדָה", "עֲבַד", "זֵתִים", "כְּקַרְקַע", "וְרַבָּנִין", "לָא", "עָבְדִין", "זֵתִים", "כְּקַרְקַע.", "מֵעַתָּה", "אִין", "יִסְבּוֹר", "רִבִּי", "יוּדָה", "כְרִבִּי", "לִיעֶזֶר.", "דְּרִבִּי", "לִיעֶזֶר", "אָמַר", "הַמַּעְשְׂרוֹת", "שֶׁלָּהֶן", "שֶׁעַל", "מְנָת", "כֵּן", "בָּאוּ.", "וְהָכָא", "כֹּהֵן", "וְלֵוִי", "שֶׁקִּיבְּלוּ", "שָׂדֶה", "מִיִּשְׂרָאֵל", "הַמַּעְשֶׁרוֹת", "שֶׁלָּהֶן", "שֶׁעַל", "מְנָת", "כֵּן", "בָּאוּ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def award (land agreement : Bool) := land && agreement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוּדָה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 2 = ["כְרִבִּי", "לִיעֶזֶר."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 10 = ["רִבִּי", "יוּדָה", "עֲבַד", "זֵתִים", "כְּקַרְקַע", "וְרַבָּנִין", "לָא", "עָבְדִין", "זֵתִים", "כְּקַרְקַע."] ∧
     (words.drop 23).take 4 = ["שֶׁעַל", "מְנָת", "כֵּן", "בָּאוּ."]) ∧
    (award true a ≠ award false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 9 = ["דְּרִבִּי", "לִיעֶזֶר", "אָמַר", "הַמַּעְשְׂרוֹת", "שֶׁלָּהֶן", "שֶׁעַל", "מְנָת", "כֵּן", "בָּאוּ."] ∧
     (words.drop 27).take 12 = ["וְהָכָא", "כֹּהֵן", "וְלֵוִי", "שֶׁקִּיבְּלוּ", "שָׂדֶה", "מִיִּשְׂרָאֵל", "הַמַּעְשֶׁרוֹת", "שֶׁלָּהֶן", "שֶׁעַל", "מְנָת", "כֵּן", "בָּאוּ."]) ∧
    (let a := (words.drop 21).take 6; let b := words.drop 33; a.map letters = b.map letters ∧ a.head? ≠ b.head? ∧ a.tail = b.tail) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudahAndTheOlivesAsLand
