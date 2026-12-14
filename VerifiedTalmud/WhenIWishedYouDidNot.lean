import VerifiedTalmud.Catalog
/-! 7a:30–31. The flags record willingness on each side. At the bush only the first held; now only the second. Each act of restraint at the bush earns one reward, so three acts earn three. -/
namespace Talmud.WhenIWishedYouDidNot
open Catalog

def paragraph30 : List String := ["(שמות", "לג,", "כ)", "ויאמר", "לא", "תוכל", "לראות", "את", "פני", "תנא", "משמיה", "דר'", "יהושע", "בן", "קרחה", "כך", "א\"ל", "הקב\"ה", "למשה", "כשרציתי", "לא", "רצית", "עכשיו", "שאתה", "רוצה", "איני", "רוצה"]
def paragraph31 : List String := ["ופליגא", "דר'", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "דא\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "בשכר", "שלש", "זכה", "לשלש"]

def words : List String := paragraph30 ++ paragraph31
abbrev shown (godWilling mosesWilling : Bool) := godWilling && mosesWilling
abbrev rewards (acts : Nat) := acts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 12).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «moses» then decide ((words.drop 18).take 1 = ["למשה"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 29).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 39).take 2 = ["יונתן", "בשכר"]) else
  false

theorem textualCase (g m : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 19).take 8 = ["כשרציתי", "לא", "רצית", "עכשיו", "שאתה", "רוצה", "איני", "רוצה"]) ∧
    (shown true false = false ∧ shown false true = false ∧ (shown g m = true ↔ g = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

theorem consequence (a : Nat) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 40).take 4 = ["בשכר", "שלש", "זכה", "לשלש"]) ∧
    (rewards 3 = 3 ∧ (a = 3 → rewards a = a)) := by
  refine ⟨by decide, ?_⟩
  unfold rewards
  omega

end Talmud.WhenIWishedYouDidNot
