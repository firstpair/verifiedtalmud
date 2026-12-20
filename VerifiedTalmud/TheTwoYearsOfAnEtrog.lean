import VerifiedTalmud.Catalog
/-! 39b:5. Test the objection from the common Sabbatical-year position ascribed here to Rabban Gamliel and Rabbi Eliezer. Use consecutive year labels and consider fruit formed by year six. In the reconstruction on 40a use picking for both tithes and the Sabbatical year. Compare the mixed decision that uses picking for tithes and fruit set for the Sabbatical year. -/
namespace Talmud.TheTwoYearsOfAnEtrog
open Catalog

def words : List String := ["אי", "הכי", "לולב", "נמי", "לולב", "בר", "ששית", "הנכנס", "לשביעית", "הוא", "אי", "הכי", "אתרוג", "נמי", "בת", "ששית", "הנכנסת", "לשביעית", "היא", "אתרוג", "בתר", "לקיטה", "אזלינן"]
def context39bp6 : List String := ["והא", "בין", "ר\"ג", "ובין", "ר'", "אליעזר", "לענין", "שביעית", "אתרוג", "בתר", "חנטה", "אזלינן", "דתנן", "אתרוג", "שוה", "לאילן", "בג'", "דרכים", "ולירק", "בדרך", "אחד"]
def context40ap3 : List String := ["שביעית", "מאן", "דכר", "שמיה", "חסורי", "מיחסרא", "והכי", "קתני", "אתרוג", "אחר", "לקיטה", "למעשר", "ואחר", "חנטה", "לשביעית", "ורבותינו", "נמנו", "באושא", "ואמרו", "אתרוג", "בתר", "לקיטה", "בין", "למעשר", "בין", "לשביעית"]


def year (picked : Bool) (setYear harvest : Nat) := if picked then harvest else setYear

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((context39bp6.drop 2).take 1 = ["ר\"ג"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context39bp6.drop 5).take 1 = ["אליעזר"]) else
  false

theorem differentDates (s h : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context39bp6.drop 6).take 6 = ["לענין", "שביעית", "אתרוג", "בתר", "חנטה", "אזלינן"] ∧
     (words.drop 4).take 6 = ["לולב", "בר", "ששית", "הנכנס", "לשביעית", "הוא"] ∧
     (words.drop 19).take 4 = ["אתרוג", "בתר", "לקיטה", "אזלינן"]) ∧
    (s ≤ 6 → 6 ≤ h → h ≤ 7 → (year true s h = 7 ∧ year false s h ≠ 7 ↔ h = 7)) := by
  refine ⟨by decide, ?_⟩
  simp [year] <;> omega

theorem ushaDecision (s h : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context40ap3.drop 15).take 11 = ["ורבותינו", "נמנו", "באושא", "ואמרו", "אתרוג", "בתר", "לקיטה", "בין", "למעשר", "בין", "לשביעית"] ∧
     (words.drop 10).take 9 = ["אי", "הכי", "אתרוג", "נמי", "בת", "ששית", "הנכנסת", "לשביעית", "היא"]) ∧
    ((year true s h, year true s h) ≠ (year true s h, year false s h) ↔ s ≠ h) := by
  refine ⟨by decide, ?_⟩
  simp [year, ne_comm]

end Talmud.TheTwoYearsOfAnEtrog
