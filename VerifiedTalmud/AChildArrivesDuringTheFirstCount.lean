import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:1, 13b:2, 13b:4. In the continuation of Ben Reḥumi’s inquiry to Abaye, compare the speaker’s child and a third person’s. Agreement when both events coincide cannot decide which reading was intended. Assume birth while the personal count is under way. With a prior conditional promise, suspend the personal count for the child’s term and credit the days already kept. Ignore extra waiting for shaving. Use Rava’s nested question about counting the first twenty days. Calculate the hair-growth interval remaining out of thirty or one hundred without deciding whether those earlier days count. -/
namespace Talmud.AChildArrivesDuringTheFirstCount
open Catalog

def paragraph1 : List String := ["כסיפא", "ליה", "מילתא", "אמר", "הריני", "נזיר", "לכשיהא", "לפלוני", "בן", "ושמע", "חבירו", "ואמר", "ואני", "מהו", "מי", "אמרינן", "שלא", "בפניו", "אנפשיה", "קאמר", "או", "דילמא", "הכי", "קאמר", "ליה", "רחימנא", "ליה", "כוותיך", "תיבעי:"]
def paragraph2 : List String := ["מתני׳", "הריני", "נזיר", "ונזיר", "כשיהיה", "לי", "בן", "התחיל", "מונה", "את", "שלו", "ואח\"כ", "נולד", "לו", "בן", "משלים", "את", "שלו", "ואח\"כ", "מונה", "את", "של", "בנו", "הריני", "נזיר", "כשיהיה", "לי", "בן", "ונזיר", "התחיל", "מונה", "את", "שלו", "ואח\"כ", "נולד", "לו", "בן", "מניח", "את", "שלו", "ומונה", "את", "של", "בנו", "ואח\"כ", "משלים", "את", "שלו:"]
def paragraph4 : List String := ["ותיבעי", "ליה", "נזירות", "מועטת", "חדא", "מגו", "חדא", "קא", "מיבעיא", "ליה"]
def context13ap9 : List String := ["בעא", "מיניה", "בן", "רחומי", "מאביי", "הריני", "נזיר", "לכשיהא", "לי", "בן", "ושמע", "חבירו", "ואמר", "ועלי", "מהו", "אדיבוריה", "משמע", "או", "אגופיה", "משמע"]
def context13ap10 : List String := ["את\"ל", "אגופיה", "משמע", "אמר", "הריני", "נזיר", "לכשיהא", "לי", "בן", "ושמע", "חבירו", "ואמר", "ואני", "מהו", "אנפשיה", "קאמר", "או", "דילמא", "ה\"ק", "רחימנא", "לך", "כוותיך", "את\"ל", "כל", "באנפיה"]
def context13bp3 : List String := ["גמ׳", "בעי", "רבא", "אמר", "הריני", "נזיר", "לאחר", "עשרים", "יום", "ומעכשיו", "מאה", "יום", "מהו", "כיון", "דהלין", "מאה", "בעשרין", "לא", "שלמין", "לא", "חיילין", "או", "דילמא", "כיון", "דאית", "ליה", "גידול", "שער", "לבסוף", "חיילין"]
def context14ap1 : List String := ["את\"ל", "נזירות", "מועטת", "כיון", "דעשרה", "יומין", "הוא", "דיתרין", "לא", "סליק", "ליה", "הלין", "עשרה", "ודאי", "נזיר", "מאה", "יום", "כיון", "דאית", "ליה", "תמנין", "יומין", "לבסוף", "סלקין", "ליה", "או", "לא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph4

def ownCompletion (childFirst : Bool) (length childTerm : Nat) :=
  length + if childFirst then childTerm else 0
def remaining (full elapsed : Nat) := full - elapsed

def inPassage (p : Person) : Bool :=
  if p = «ben-rehumi» then decide ((context13ap9.drop 2).take 2 = ["בן", "רחומי"]) else
  if p = «abaye» then decide ((context13ap9.drop 4).take 1 = ["מאביי"]) else
  if p = «rava» then decide ((context13bp3.drop 1).take 2 = ["בעי", "רבא"]) else
  false

theorem absent (preferOwn own third : Bool) :
    (inPassage «ben-rehumi» = true ∧
     inPassage «abaye» = true ∧
     (context13ap10.drop 16).take 6 = ["או", "דילמא", "ה\"ק", "רחימנא", "לך", "כוותיך"] ∧
     (words.drop 16).take 4 = ["שלא", "בפניו", "אנפשיה", "קאמר"] ∧
     (words.drop 25).take 4 = ["רחימנא", "ליה", "כוותיך", "תיבעי:"]) ∧
    (((if preferOwn then own else third) = (if preferOwn then third else own)) ↔ own = third) := by
  refine ⟨by decide, ?_⟩
  cases preferOwn <;> cases own <;> cases third <;> decide

theorem priority (e n c : Nat) :
    ((words.drop 44).take 8 = ["משלים", "את", "שלו", "ואח\"כ", "מונה", "את", "של", "בנו"] ∧
     (words.drop 66).take 11 = ["מניח", "את", "שלו", "ומונה", "את", "של", "בנו", "ואח\"כ", "משלים", "את", "שלו:"]) ∧
    (e < n → e + c + (n-e) = ownCompletion false n c + c ∧ ownCompletion true n c = n+c) := by
  refine ⟨by decide, ?_⟩
  simp [ownCompletion] <;> omega

theorem nested (e : Nat) :
    (inPassage «rava» = true ∧
     (context14ap1.drop 17).take 6 = ["כיון", "דאית", "ליה", "תמנין", "יומין", "לבסוף"] ∧
     (words.drop 77).take 10 = ["ותיבעי", "ליה", "נזירות", "מועטת", "חדא", "מגו", "חדא", "קא", "מיבעיא", "ליה"]) ∧
    (e = 20 → remaining 30 e = 10 ∧ remaining 100 e = 80 ∧ remaining 30 e < 30 ∧ 30 ≤ remaining 100 e) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

end Talmud.AChildArrivesDuringTheFirstCount
