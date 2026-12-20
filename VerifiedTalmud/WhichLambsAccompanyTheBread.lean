import VerifiedTalmud.Catalog
/-! 45b:12, 45b:13, 45b:25. Rabbi Akiva distinguishes independent offerings from those occasioned by the bread. Even with the same lamb count and total headcount, the ordered allocations of bulls and rams differ. Use the change of order as the stated premise for separate lists. Count only bulls and rams. Fulfilling both requires three of each, beyond either alternative alone. Rabbi Yoḥanan identifies slaughter as establishing mutual dependence. Ulla’s later question concerns earlier waving. Whether waving also binds matters only if it occurred and slaughter has not occurred. -/
namespace Talmud.WhichLambsAccompanyTheBread
open Catalog

def paragraph12 : List String := ["ודלמא", "פרים", "ואילים", "לאו", "אינהו", "הא", "כבשים", "אינהו", "נינהו", "מדהני", "אישתנו", "הני", "נמי", "דאחריני"]
def paragraph13 : List String := ["ופרים", "ואילים", "ממאי", "דאישתנו", "דלמא", "הכי", "קאמר", "רחמנא", "אי", "בעי", "פר", "ושני", "אילים", "ליקרב", "אי", "בעי", "שני", "פרים", "ואיל", "אחד", "ליקרב", "מדאישתני", "סדרן", "ש\"מ", "אחריני", "נינהו:"]
def paragraph25 : List String := ["אמר", "ר'", "יוחנן", "הכל", "מודים"]
def context45bp10 : List String := ["ר\"ע", "אומר", "יכול", "הן", "הן", "כבשים", "האמורים", "כאן", "הן", "הן", "כבשים", "האמורים", "בחומש", "הפקודים", "אמרת", "כשאתה", "מגיע", "אצל", "פרים", "ואילים", "אינן", "הן", "אלא", "הללו", "באין", "בגלל", "עצמן", "והללו", "באין", "בגלל", "לחם"]
def context46ap1 : List String := ["שאם", "הוזקקו", "זה", "לזה", "שמעכבין", "זה", "את", "זה", "ואיזה", "הוא", "זיקה", "שלהן", "שחיטה"]
def context46ap2 : List String := ["אמר", "עולא", "בעו", "במערבא", "תנופה", "עושה", "זיקה", "או", "אינו", "עושה", "זיקה"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph25

def total (bulls rams lambs : Nat) := bulls + rams + lambs
def linked (slaughter waved byWaving : Bool) := slaughter || (waved && byWaving)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context45bp10.drop 0).take 2 = ["ר\"ע", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 3 = ["יוחנן", "הכל", "מודים"]) else
  false

theorem sameLambCount (k : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (context45bp10.drop 23).take 8 = ["הללו", "באין", "בגלל", "עצמן", "והללו", "באין", "בגלל", "לחם"] ∧
     (words.drop 0).take 9 = ["ודלמא", "פרים", "ואילים", "לאו", "אינהו", "הא", "כבשים", "אינהו", "נינהו"] ∧
     (words.drop 9).take 5 = ["מדהני", "אישתנו", "הני", "נמי", "דאחריני"]) ∧
    (total 1 2 k = total 2 1 k ∧ ((1,2,k) : Nat × Nat × Nat) ≠ (2,1,k)) := by
  refine ⟨by decide, ?_⟩
  simp [total]

theorem choice (b r : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 13 = ["אי", "בעי", "פר", "ושני", "אילים", "ליקרב", "אי", "בעי", "שני", "פרים", "ואיל", "אחד", "ליקרב"] ∧
     (words.drop 35).take 2 = ["מדאישתני", "סדרן"]) ∧
    ((3 ≤ b ∧ 3 ≤ r) → total b r 0 > total 1 2 0 ∧ total b r 0 > total 2 1 0) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem bond (s w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context46ap1.drop 8).take 5 = ["ואיזה", "הוא", "זיקה", "שלהן", "שחיטה"] ∧
     (context46ap2.drop 4).take 7 = ["תנופה", "עושה", "זיקה", "או", "אינו", "עושה", "זיקה"] ∧
     (words.drop 40).take 5 = ["אמר", "ר'", "יוחנן", "הכל", "מודים"]) ∧
    (linked s w true ≠ linked s w false ↔ s = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.WhichLambsAccompanyTheBread
