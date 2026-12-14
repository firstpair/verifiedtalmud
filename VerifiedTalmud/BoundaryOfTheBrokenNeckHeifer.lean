import VerifiedTalmud.Catalog
/-! 25a:1–2. The flags mark its descent to the rough stream and the breaking of its neck. On their view descent already forbids it, so only a heifer with neither is still permitted. The red heifer, the ox sentenced to stoning and the heifer whose neck is broken: three. Rabbi Shimon is Rabbi Shimon bar Yoḥai; Rav Hamnuna is left unnamed, since the catalog has two entries for him. -/
namespace Talmud.BoundaryOfTheBrokenNeckHeifer
open Catalog

def paragraph1 : List String := ["א\"ר", "ינאי", "גבול", "שמעתי", "בה", "ושכחתי", "ונסבין", "חברייא", "למימר", "ירידתה", "לנחל", "איתן", "אוסרתה"]
def paragraph2 : List String := ["אמר", "רב", "המנונא", "מנא", "אמינא", "לה", "דתנן", "השוחט", "פרת", "חטאת", "ושור", "הנסקל", "ועגלה", "ערופה", "ר\"ש", "פוטר", "וחכמים", "מחייבין"]

def words : List String := paragraph1 ++ paragraph2
abbrev prohibited (descended neckBroken : Bool) : Bool := descended || neckBroken
abbrev listed (a b c : Nat) : Nat := a + b + c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 0).take 3 = ["א\"ר", "ינאי", "גבול"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 3 = ["ר\"ש", "פוטר", "וחכמים"]) else
  false

theorem textualCase (d n : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 4 = ["ירידתה", "לנחל", "איתן", "אוסרתה"]) ∧
    (prohibited d n = false ↔ d = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 6 = ["השוחט", "פרת", "חטאת", "ושור", "הנסקל", "ועגלה"]) ∧
    (a = 1 → b = 1 → c = 1 → listed a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold listed
  omega

end Talmud.BoundaryOfTheBrokenNeckHeifer
