import VerifiedTalmud.Catalog
/-! 113b:10–11. The flags mark that we follow Rabbi Yoḥanan and that the place is Eretz Yisrael. The flood did not come there on his view; elsewhere it did. The flags mark that they sinned with heat and that they were judged with boiling water: measure for measure needs both. -/
namespace Talmud.FloodAndBoilingWaters
open Catalog

def paragraph10 : List String := ["והא", "א\"ר", "יוחנן", "לא", "ירד", "מבול", "לא\"י", "לדברי", "ר\"ל", "קאמר"]
def paragraph11 : List String := ["והא", "קסגיא", "תיבה", "אמר", "ר\"ל", "קרניו", "קשרו", "בתיבה", "והאמר", "רב", "חסדא", "אנשי", "דור", "המבול", "ברותחין", "קלקלו", "וברותחין", "נידונו"]

def words : List String := paragraph10 ++ paragraph11
abbrev floodReached (yochananView inIsrael : Bool) : Bool := !(yochananView && inIsrael)
abbrev measureForMeasure (sinnedHot judgedHot : Bool) : Bool := sinnedHot && judgedHot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rav-chisda» then decide ((words.drop 19).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (y i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 4 = ["יוחנן", "לא", "ירד", "מבול"]) ∧
    (floodReached y i = false ↔ y = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases i <;> decide

theorem consequence (s j : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 24).take 4 = ["ברותחין", "קלקלו", "וברותחין", "נידונו"]) ∧
    (measureForMeasure s j = true ↔ s = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases j <;> decide

end Talmud.FloodAndBoilingWaters
