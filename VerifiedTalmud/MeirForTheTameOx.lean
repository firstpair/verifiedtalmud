import VerifiedTalmud.Catalog
/-! 4:2:4–5. The flag separates the tame ox from the forewarned one. The ox is thought to change its temper on seeing people in clean clothes, as on the Sabbath. -/
namespace Talmud.MeirForTheTameOx
open Catalog

def paragraph4 : List String := ["רַב", "יִרְמְיָה", "בְשֵׁם", "רַב", "אָמַר.", "הֲלָכָה", "כְרִבִּי", "מֵאִיר", "בְּתַמָּה", "וּכְרִבִּי", "יוּדָה", "בְּהַוְועֲדָה."]
def paragraph5 : List String := ["הֲוִינָן", "סָבְרִין", "מֵימַר.", "מַאי", "טַעֲמָא", "דְרִבִּי", "יוּדָה.", "מִכֵּיוָן", "דּוּ", "חֲמִי", "לוֹן", "לְבִישִׁין", "נְקִיִין", "עוֹד", "הוּא", "מְשַׁנֶּה", "דַּעְתֵּיהּ."]

def words : List String := paragraph4 ++ paragraph5
abbrev followed (tame : Bool) : Person := if tame then «rabbi-meir» else «rabbi-yehudah-b-ilai»
abbrev changesMood (seesFineClothes : Bool) := seesFineClothes

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["בְשֵׁם", "רַב"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מֵאִיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 7 = ["הֲלָכָה", "כְרִבִּי", "מֵאִיר", "בְּתַמָּה", "וּכְרִבִּי", "יוּדָה", "בְּהַוְועֲדָה."]) ∧
    (followed true = «rabbi-meir» ∧ followed false = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 4 = ["עוֹד", "הוּא", "מְשַׁנֶּה", "דַּעְתֵּיהּ."]) ∧
    (changesMood c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MeirForTheTameOx
