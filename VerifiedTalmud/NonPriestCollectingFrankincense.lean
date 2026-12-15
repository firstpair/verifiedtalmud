import VerifiedTalmud.Catalog
/-! 13b:8–9. The first flag says the collector is a priest, the second that the act counts as carrying. Rabbi Yirmeya explains that carrying without walking is carrying, and carrying by a non-priest is invalid. Removing the handful, placing it in a vessel, carrying and burning: four rites, each counted once; Rav Mari argues that placing in a vessel is significant like carrying. Plain Rav Mari is taken to be the catalog’s Rav Mari [b. Rachel]. -/
namespace Talmud.NonPriestCollectingFrankincense
open Catalog

def paragraph8 : List String := ["א\"ר", "ינאי", "ליקוט", "לבונה", "בזר", "פסול", "מ\"ט", "א\"ר", "ירמיה", "משום", "הולכה", "נגעו", "בה", "קסבר", "הולכה", "שלא", "ברגל", "שמה", "הולכה", "והולכה", "בזר", "פסולה"]
def paragraph9 : List String := ["אמר", "רב", "מרי", "אף", "אנן", "נמי", "תנינא", "זה", "הכלל", "כל", "הקומץ", "ונותן", "בכלי", "והמוליך", "והמקטיר"]

def words : List String := paragraph8 ++ paragraph9
abbrev validCollection (priest countsAsCarrying : Bool) : Bool := priest || !countsAsCarrying
abbrev piggulRites (removing placing carrying burning : Nat) : Nat := removing + placing + carrying + burning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 2 = ["ינאי", "ליקוט"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 8).take 2 = ["ירמיה", "משום"]) else
  if p = «rav-mari-b-rachel» then decide ((words.drop 22).take 3 = ["אמר", "רב", "מרי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 2).take 4 = ["ליקוט", "לבונה", "בזר", "פסול"]) ∧
    (validCollection false true = false ∧ validCollection true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 29).take 8 = ["זה", "הכלל", "כל", "הקומץ", "ונותן", "בכלי", "והמוליך", "והמקטיר"]) ∧
    (piggulRites 1 1 1 1 = 4 ∧ piggulRites 1 1 c 1 = 3 + c) := by
  refine ⟨by decide, ?_⟩
  unfold piggulRites
  omega

end Talmud.NonPriestCollectingFrankincense
