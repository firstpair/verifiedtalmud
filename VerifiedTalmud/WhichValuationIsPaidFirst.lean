import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.HairProhibition
/-! 8a:1, 8a:3–4, 8a:5–7. Rav Adda bar Ahava’s comparison across 7b and 8a fixes a purse of five. Paying four to the later vow first leaves only one for the earlier. Paid first on the earlier vow, four falls short of the five subject to its lien. The remaining one suffices for the later vow. For the Rabbis’ reading, admit the whole closed interval of possible payments. Four is an interior example, without making it sufficient in every case. In the next mishnah the unit is days. Restrict the table to the two reports given here, one day and two days. Both yield the upper endpoint. -/
namespace Talmud.WhichValuationIsPaidFirst
open Catalog

def paragraph1 : List String := ["נתן", "ארבע", "לראשונה", "ואחת", "לשניה", "ידי", "שניה", "יצא", "ידי", "ראשונה", "לא", "יצא", "כולהו", "משעבדן", "לראשונה"]
def paragraph3 : List String := ["אין", "בערכין", "פחות", "מסלע", "ולא", "יתר", "כו':", "הא", "תו", "למה", "לי"]
def paragraph4 : List String := ["הא", "קמשמע", "לן", "פחות", "מסלע", "הוא", "דליכא", "הא", "יתר", "על", "סלע", "איכא", "יתר", "על", "חמשים", "הוא", "דליכא", "הא", "פחות", "מחמשים", "איכא", "וסתמא", "כרבנן:"]
def paragraph5 : List String := ["מתני׳", "אין", "פתח", "בטועה", "פחות", "משבעה", "ולא", "יתר", "על", "י\"ז:"]
def paragraph6 : List String := ["גמ׳", "ת\"ר", "טועה", "שאמרה", "יום", "אחד", "טמא", "ראיתי", "פתחה", "שבעה", "עשר"]
def paragraph7 : List String := ["שני", "ימים", "טמא", "ראיתי", "פתחה", "שבעה", "עשר"]
def context7bp22 : List String := ["א\"ר", "אדא", "בר", "אהבה", "היו", "בידיו", "חמש", "סלעים", "ואמר", "ערכי", "עלי", "וחזר", "ואמר", "ערכי", "עלי", "ונתן", "ארבע", "לשניה", "ואחד", "לראשונה", "יצא", "ידי", "שתיהן"]
def context7bp23 : List String := ["מ\"ט", "ב\"ח", "מאוחר", "שקדם", "וגבה", "מה", "שגבה", "גבה"]
def context7bp24 : List String := ["בעידנא", "דיהיב", "לשניה", "משעבד", "לראשונה", "בעידנא", "דיהיב", "לראשונה", "תו", "לית", "ליה"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7

def meets (available paid : Nat) := decide (available ≤ paid)
def inRange (n : Nat) := decide (1 ≤ n ∧ n ≤ 50)
def opening (observed : Nat) := if observed ≤ 2 then some 17 else none

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-valuations» then decide ((context7bp22.drop 0).take 4 = ["א\"ר", "אדא", "בר", "אהבה"]) else
  false

theorem order (s f : Nat) :
    (inPassage «rav-adda-b-ahavah-valuations» = true ∧
     (context7bp23.drop 1).take 4 = ["ב\"ח", "מאוחר", "שקדם", "וגבה"] ∧
     (context7bp24.drop 5).take 6 = ["בעידנא", "דיהיב", "לראשונה", "תו", "לית", "ליה"] ∧
     (words.drop 0).take 5 = ["נתן", "ארבע", "לראשונה", "ואחת", "לשניה"] ∧
     (words.drop 12).take 3 = ["כולהו", "משעבדן", "לראשונה"]) ∧
    (HairProhibition.collection s f → meets (5-s) f = true ∧ meets 5 s = false ∧ meets (5-s) 1 = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  obtain ⟨h₁,h₂,_⟩ := HairProhibition.balance s f h
  simp [meets] <;> omega

theorem between (n : Nat) :
    ((words.drop 15).take 6 = ["אין", "בערכין", "פחות", "מסלע", "ולא", "יתר"] ∧
     (words.drop 33).take 5 = ["הא", "יתר", "על", "סלע", "איכא"] ∧
     (words.drop 43).take 4 = ["הא", "פחות", "מחמשים", "איכא"]) ∧
    (inRange 4 = true ∧ (inRange n = false ↔ n = 0 ∨ 50 < n)) := by
  refine ⟨by decide, ?_⟩
  simp [inRange] <;> omega

theorem openingDays (n : Nat) :
    ((words.drop 50).take 5 = ["אין", "פתח", "בטועה", "פחות", "משבעה"] ∧
     (words.drop 63).take 7 = ["יום", "אחד", "טמא", "ראיתי", "פתחה", "שבעה", "עשר"] ∧
     (words.drop 70).take 7 = ["שני", "ימים", "טמא", "ראיתי", "פתחה", "שבעה", "עשר"]) ∧
    (1 ≤ n → n ≤ 2 → opening n = some 17 ∧ (7:Nat) ≤ 17) := by
  refine ⟨by decide, ?_⟩
  intro _ h
  simp [opening,h]

end Talmud.WhichValuationIsPaidFirst
