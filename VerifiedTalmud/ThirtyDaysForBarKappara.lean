import VerifiedTalmud.Catalog
/-! 16a:22. Distinguish the minimum in the earlier teaching from a proposed exact duration in the discussion following Rav Ḥisda’s statement. Bar Kappara’s thirty days satisfy the former and exceed the latter. Rabbi Shimon reports to his father. The later reply singles out a rebuke by the Nasi. Compare the two observed benchmarks without making thirty a universal statutory minimum. -/
namespace Talmud.ThirtyDaysForBarKappara
open Catalog

def words : List String := ["אזל", "א\"ל", "לאבוה", "איקפד", "אתא", "בר", "קפרא", "לאיתחזויי", "ליה", "א\"ל", "בר", "קפרא", "איני", "מכירך", "מעולם", "ידע", "דנקט", "מילתא", "בדעתיה", "נהג", "נזיפותא", "בנפשיה", "תלתין", "יומין"]
def context16ap21 : List String := ["אמר", "רב", "חסדא", "נידוי", "שלנו", "כנזיפה", "שלהן", "ונזיפה", "דידהו", "שבעה", "ותו", "לא", "והא", "ר\"ש", "בר", "רבי", "ובר", "קפרא", "הוו", "יתבי", "וקא", "גרסי", "קשיא", "להו", "שמעתא", "א\"ל", "ר\"ש", "לבר", "קפרא", "דבר", "זה", "צריך", "רבי", "א\"ל", "בר", "קפרא", "לר\"ש", "ומה", "רבי", "אומר", "בדבר", "זה"]
def context16ap20 : List String := ["ת\"ר", "אין", "נידוי", "פחות", "מל'", "יום", "ואין", "נזיפה", "פחות", "מז'", "ימים", "ואף", "על", "פי", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "(במדבר", "יב,", "יד)", "ואביה", "ירק", "ירק", "בפניה", "הלא", "תכלם", "שבעת", "ימים"]
def context16bp10 : List String := ["אלמא", "נזיפה", "דידהו", "תלתין", "יומין", "נזיפת", "נשיא", "שאני"]


def atLeast (minimumDays observed : Nat) := minimumDays ≤ observed

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 4).take 3 = ["אתא", "בר", "קפרא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((context16ap21.drop 13).take 3 = ["ר\"ש", "בר", "רבי"]) else
  if p = «rav-chisda» then decide ((context16ap21.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabi» then decide ((context16ap21.drop 29).take 4 = ["דבר", "זה", "צריך", "רבי"]) else
  false

theorem minimum (n : Nat) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rav-chisda» = true ∧
     (context16ap20.drop 6).take 5 = ["ואין", "נזיפה", "פחות", "מז'", "ימים"] ∧
     (words.drop 19).take 5 = ["נהג", "נזיפותא", "בנפשיה", "תלתין", "יומין"]) ∧
    (n = 30 → atLeast 7 n ∧ ¬(n ≤ 7) ∧ n - 7 = 23) := by
  refine ⟨by decide, ?_⟩
  unfold atLeast
  omega

theorem president (d : Nat) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     inPassage «rabi» = true ∧
     (context16bp10.drop 5).take 3 = ["נזיפת", "נשיא", "שאני"] ∧
     (words.drop 0).take 4 = ["אזל", "א\"ל", "לאבוה", "איקפד"] ∧
     (words.drop 12).take 3 = ["איני", "מכירך", "מעולם"]) ∧
    (atLeast 7 d ∧ ¬atLeast 30 d ↔ 7 ≤ d ∧ d ≤ 29) := by
  refine ⟨by decide, ?_⟩
  unfold atLeast
  omega

end Talmud.ThirtyDaysForBarKappara
