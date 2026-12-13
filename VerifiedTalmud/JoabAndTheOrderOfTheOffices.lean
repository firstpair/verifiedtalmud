import VerifiedTalmud.Catalog
/-! 4a:1–2. Locate the first identification with the Sanhedrin, the mention of Abiathar, the two groups and the final reference to the commander. The four anchors are strictly ordered, and the commander’s title and name occupy the final four words. Removing the conjunction from the second name and comparing Hebrew letters, both names recur at the start of successive three-word explanations. Each is followed by two words before the next name or the transition to Joab. -/
namespace Talmud.JoabAndTheOrderOfTheOffices
open Catalog

def paragraph1 : List String := ["בניהו", "בן", "יהוידע", "זה", "סנהדרין", "ואביתר", "אלו", "אורים", "ותומים"]
def paragraph2 : List String := ["וכן", "הוא", "אומר", "(שמואל", "ב", "כ,", "כג)", "ובניהו", "בן", "יהוידע", "על", "הכרתי", "ועל", "הפלתי", "ולמה", "נקרא", "שמם", "כרתי", "ופלתי", "כרתי", "שכורתים", "דבריהם", "פלתי", "שמופלאים", "בדבריהם", "ואח\"כ", "שר", "צבא", "למלך", "יואב"]

def words : List String := paragraph1 ++ paragraph2
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def line := [0, 5, 20, 35]

def inPassage (p : Person) : Bool :=
  if p = «yoav» then decide ((words.drop 38).take 1 = ["יואב"]) else
  false

theorem textualCase  :
    (inPassage «yoav» = true ∧
     (words.drop 0).take 5 = ["בניהו", "בן", "יהוידע", "זה", "סנהדרין"] ∧
     (words.drop 5).take 4 = ["ואביתר", "אלו", "אורים", "ותומים"] ∧
     (words.drop 34).take 5 = ["ואח\"כ", "שר", "צבא", "למלך", "יואב"]) ∧
    (line.Pairwise (· < ·) ∧ line.getLast? = some (words.length-4)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yoav» = true ∧
     (words.drop 28).take 6 = ["כרתי", "שכורתים", "דבריהם", "פלתי", "שמופלאים", "בדבריהם"] ∧
     (words.drop 34).take 5 = ["ואח\"כ", "שר", "צבא", "למלך", "יואב"]) ∧
    (let i := 28; let j := 31; (words[i]?.map letters) = (words[i-2]?.map letters) ∧ (words[j]?.map letters) = (words[i-1]?.map (fun s => (letters s).drop 1)) ∧ i+3 = j ∧ j+3 = 34) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JoabAndTheOrderOfTheOffices
