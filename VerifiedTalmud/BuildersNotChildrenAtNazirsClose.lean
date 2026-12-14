import VerifiedTalmud.Catalog
/-! 66b:4. Torah scholars increase peace in the world, from “all your children shall be taught of the Lord, and great shall be the peace of your children”. The flags mark a scholar and being taught. Read not “your children” (banayikh) but “your builders” (bonayikh): scholars build peace. Codes: 1 the written vowels, 2 the homiletic ones. -/
namespace Talmud.BuildersNotChildrenAtNazirsClose
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "א\"ר", "חנינא", "תלמידי", "חכמים", "מרבים", "שלום", "בעולם", "שנאמר", "(ישעיהו", "נד,", "יג)", "וכל", "בניך", "למודי", "ה'", "ורב", "שלום", "בניך:"]

abbrev increasesPeace (scholar taught : Bool) := scholar && taught
abbrev reading (vowels : Nat) : String := if vowels = 1 then "banayikh" else "bonayikh"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 2 = ["א\"ר", "חנינא"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 5).take 5 = ["תלמידי", "חכמים", "מרבים", "שלום", "בעולם"]) ∧
    (increasesPeace s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 8).take 3 = ["שלום", "בעולם", "שנאמר"]) ∧
    (reading 2 = "bonayikh" ∧ reading 1 ≠ reading 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuildersNotChildrenAtNazirsClose
