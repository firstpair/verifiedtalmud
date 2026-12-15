import VerifiedTalmud.Catalog
/-! 56a:16–17. Fix a full day of soaking. The second flag after start covers the remainder of that period. The stricter position requires lukewarm water throughout the same period. -/
namespace Talmud.WarmthThroughoutTheSoakingPeriod
open Catalog

def paragraph16 : List String := ["אם", "יכולין", "להשרות", "בעי", "רבי", "ירמיה", "תחילתו", "וסופו", "בפושרין", "או", "דלמא", "תחילתו", "אף", "על", "פי", "שאין", "סופו"]
def paragraph17 : List String := ["ת\"ש", "דתניא", "כמה", "היא", "שרייתן", "בפושרין", "יהודה", "בן", "נקוסא", "אומר", "מעת", "לעת", "תחילתו", "אף", "על", "פי", "שאין", "סופו", "רשב\"ג", "אומר", "צריכין", "שיהו", "פושרין", "מעת", "לעת"]

def words : List String := paragraph16 ++ paragraph17
abbrev qualifies (strict start rest : Bool) := start && (!strict || rest)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 4).take 2 = ["רבי", "ירמיה"]) else
  if p = «rabbi-yehuda-b-nekosa» then decide ((words.drop 23).take 3 = ["יהודה", "בן", "נקוסא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 35).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 6 = ["בעי", "רבי", "ירמיה", "תחילתו", "וסופו", "בפושרין"] ∧
     (words.drop 23).take 12 = ["יהודה", "בן", "נקוסא", "אומר", "מעת", "לעת", "תחילתו", "אף", "על", "פי", "שאין", "סופו"]) ∧
    (qualifies false s r = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 35).take 7 = ["רשב\"ג", "אומר", "צריכין", "שיהו", "פושרין", "מעת", "לעת"]) ∧
    (qualifies true s r ≠ qualifies false s r ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.WarmthThroughoutTheSoakingPeriod
