import VerifiedTalmud.Catalog
/-! 104a:1–2. He relies on a baker for his bread, so his mind is not settled enough to answer. The flags mark a settled mind and a question put to him. The English supplies the name Rabbi Beivai, which the Hebrew does not give. Rav Yosef: Rabbi Yehuda (the Tanna, bar Il’ai) was the instructor of the Nasi’s house and ruled by his own tradition that the blood of a carcass is impure. The flags mark Rabbi Yehuda’s view and blood of a carcass. -/
namespace Talmud.InstructorOfTheNasisHouse
open Catalog

def paragraph1 : List String := ["וההוא", "גברא", "על", "פלטר", "סמיך"]
def paragraph2 : List String := ["מאי", "הוי", "עלה", "אמר", "רב", "יוסף", "רבי", "יהודה", "מוריינא", "דבי", "נשיאה", "הוה", "ואורי", "ליה", "כשמעתיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev answers (settled question : Bool) := settled && question
abbrev impureBlood (yehudaView carcass : Bool) := yehudaView && carcass

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 5 = ["רבי", "יהודה", "מוריינא", "דבי", "נשיאה"]) else
  false

theorem textualCase (s q : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["וההוא", "גברא", "על", "פלטר", "סמיך"]) ∧
    (answers s q = true ↔ s = true ∧ q = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases q <;> decide

theorem consequence (y c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 3 = ["ואורי", "ליה", "כשמעתיה"]) ∧
    (impureBlood y c = true ↔ y = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases c <;> decide

end Talmud.InstructorOfTheNasisHouse
