import VerifiedTalmud.Catalog
/-! 56a:1–2, 56a:3–4, 56a:5, 56a:9. Use Rami bar Ḥama’s case with both uncertainties. For an ordinary thirty-day term distinguish eating sacred food from drinking wine or becoming impure through the dead. Use an equal-period model, with one year as a unit for the reported long example. The ratio concerns counts of terms and requires no assumption about exact lengths of calendar years. For this comparison use equal periods measured in days. Three periods plus thirty agrees with four exactly at thirty and is shorter for every longer period. In Rav Ashi’s cited argument both the confirmed period and the subsequent counting period involve shaving. Quarantine lacks it. Holding the other proposed resemblance fixed does not erase that difference. -/
namespace Talmud.TwoPeriodsAndFourPeriods
open Catalog

def paragraph1 : List String := ["אוכל", "בקדשים", "לאחר", "ששים", "יום"]
def paragraph2 : List String := ["ושותה", "יין", "ומיטמא", "למתים", "לאחר", "מאה", "ועשרים", "יום"]
def paragraph3 : List String := ["ותני", "עלה", "במה", "דברים", "אמורים", "בנזירות", "מועטת", "אבל", "בנזירות", "בת", "שנה", "אוכל", "בקדשים", "לאחר", "שתי", "שנים"]
def paragraph4 : List String := ["ושותה", "יין", "ומיטמא", "למתים", "לאחר", "ארבע", "שנים"]
def paragraph5 : List String := ["ואי", "סלקא", "דעתך", "סלקין", "ליה", "יומי", "תיסגי", "ליה", "בשלש", "שנים", "ושלשים", "יום"]
def paragraph9 : List String := ["ואין", "לי", "אלא", "ימי", "חלוטו", "ימי", "ספרו", "מנין", "ודין", "הוא"]
def context55bp2 : List String := ["מתיב", "רמי", "בר", "חמא", "נזיר", "שהיה", "טמא", "בספק", "ומוחלט", "בספק"]
def context56ap6 : List String := ["ועוד", "מתיב", "רב", "אשי", "אין", "לי", "אלא", "ימי", "טומאה", "שאין", "עולין", "לו", "מן", "המנין", "ימי", "חלוטו", "מנין", "ודין", "הוא", "ימי", "טומאה", "מגלח", "ומביא", "קרבן", "וימי", "חלוטו", "מגלח", "ומביא", "קרבן", "מה", "ימי", "טומאתו", "אין", "עולין", "לו", "מן", "המנין", "אף", "ימי", "חלוטו", "אין", "עולין", "לו", "מן", "המנין"]
def context56bp1 : List String := ["מה", "ימי", "חלוטו", "טעון", "תגלחת", "אף", "ימי", "ספרו", "ומה", "ימי", "חלוטו", "אין", "עולין", "לו", "מן", "המנין", "אף", "ימי", "ספרו"]
def context56bp3 : List String := ["אמרת", "לא", "אם", "אמרת", "בימי", "חלוטו", "שכן", "חלוטו", "טעון", "תגלחת", "ומביא", "קרבן", "לפיכך", "אין", "עולין", "תאמר", "בימי", "הסגרו", "שאין", "טעון", "תגלחת", "ואינו", "מביא", "קרבן", "לפיכך", "יעלו", "למנין"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph9

def sacred (period : Nat) := 2 * period
def wine (period : Nat) := 4 * period
def creditedAlternative (period : Nat) := 3 * period + 30

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context55bp2.drop 0).take 4 = ["מתיב", "רמי", "בר", "חמא"]) else
  if p = «rav-ashi» then decide ((context56ap6.drop 1).take 3 = ["מתיב", "רב", "אשי"]) else
  false

theorem shortTerm :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 5 = ["אוכל", "בקדשים", "לאחר", "ששים", "יום"] ∧
     (words.drop 9).take 4 = ["לאחר", "מאה", "ועשרים", "יום"]) ∧
    (sacred 30 = 60 ∧ wine 30 = 120 ∧ wine 30 - sacred 30 = 60) := by
  refine ⟨by decide, ?_⟩
  decide

theorem yearTerm (n : Nat) :
    ((words.drop 21).take 8 = ["בנזירות", "בת", "שנה", "אוכל", "בקדשים", "לאחר", "שתי", "שנים"] ∧
     (words.drop 33).take 3 = ["לאחר", "ארבע", "שנים"]) ∧
    (wine n = 2 * sacred n ∧ wine n - sacred n = sacred n) := by
  refine ⟨by decide, ?_⟩
  unfold wine sacred
  omega

theorem counterfactual (n : Nat) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 42).take 6 = ["תיסגי", "ליה", "בשלש", "שנים", "ושלשים", "יום"]) ∧
    ((creditedAlternative n = wine n ↔ n = 30) ∧ (creditedAlternative n < wine n ↔ 30 < n)) := by
  refine ⟨by decide, ?_⟩
  unfold creditedAlternative wine
  omega

theorem extension (shaves shared : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context56bp1.drop 5).take 3 = ["אף", "ימי", "ספרו"] ∧
     (context56bp3.drop 18).take 6 = ["שאין", "טעון", "תגלחת", "ואינו", "מביא", "קרבן"] ∧
     (words.drop 53).take 5 = ["ימי", "ספרו", "מנין", "ודין", "הוא"]) ∧
    ((shaves && shared) ≠ shared ↔ shared = true ∧ shaves = false) := by
  refine ⟨by decide, ?_⟩
  cases shaves <;> cases shared <;> decide

end Talmud.TwoPeriodsAndFourPeriods
