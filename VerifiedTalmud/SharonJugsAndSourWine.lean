import VerifiedTalmud.Catalog
/-! 97b:11–12. In a hundred classify the inferior jugs as attractive and pitched or failing those conditions. The baraita restricts even the ten allowed by the Mishnah. Count a mistaken sale or protection until Shavuot as grounds for a claim. The spiced-wine condition continues on 98a. Leave later limits on liability aside. -/
namespace Talmud.SharonJugsAndSourWine
open Catalog

def paragraph11 : List String := ["קנקנים", "בשרון", "וכו':", "תאנא", "פיטסות", "נאות", "ומגופרות:"]
def paragraph12 : List String := ["מתני׳", "המוכר", "יין", "לחבירו", "והחמיץ", "אינו", "חייב", "באחריותו", "ואם", "ידוע", "שיינו", "מחמיץ", "הרי", "זה", "מקח", "טעות", "ואם", "אמר", "לו", "יין"]

def words : List String := paragraph11 ++ paragraph12
def context93bp14 : List String := ["מתני׳", "המוכר", "פירות", "לחבירו", "הרי", "זה", "מקבל", "עליו", "רובע", "טנופת", "לסאה", "תאנים", "מקבל", "עליו", "עשר", "מתולעות", "למאה", "מרתף", "של", "יין", "מקבל", "עליו", "עשר", "קוססות", "למאה", "קנקנים", "בשרון", "מקבל", "עליו", "עשר", "פיטסות", "למאה:"]
def context98ap1 : List String := ["מבושם", "אני", "מוכר", "לך", "חייב", "להעמיד", "לו", "עד", "העצרת", "וישן", "משל", "אשתקד", "ומיושן", "משל", "ג'", "שנים:"]
def acceptable (fine poor : Nat) := fine+poor ≤ 10 ∧ poor = 0
def claim (soured known spiced byFestival : Bool) := soured && (known || (spiced && byFestival))

theorem textualCase (n : Nat) :
    ((words.drop 0).take 2 = ["קנקנים", "בשרון"] ∧
     (words.drop 4).take 3 = ["פיטסות", "נאות", "ומגופרות:"]) ∧
    (((context93bp14.drop 25).take 7 = ["קנקנים", "בשרון", "מקבל", "עליו", "עשר", "פיטסות", "למאה:"]) ∧ (acceptable n 0 ↔ n ≤ 10 ∧ ¬ acceptable n 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold acceptable
  omega

theorem consequence (bad known timely : Bool) :
    ((words.drop 8).take 7 = ["המוכר", "יין", "לחבירו", "והחמיץ", "אינו", "חייב", "באחריותו"] ∧
     (words.drop 15).take 8 = ["ואם", "ידוע", "שיינו", "מחמיץ", "הרי", "זה", "מקח", "טעות"] ∧
     (words.drop 23).take 4 = ["ואם", "אמר", "לו", "יין"]) ∧
    (((context98ap1.drop 0).take 9 = ["מבושם", "אני", "מוכר", "לך", "חייב", "להעמיד", "לו", "עד", "העצרת"]) ∧ (claim bad known true timely ≠ claim bad known false timely ↔ bad = true ∧ known = false ∧ timely = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases bad <;> cases known <;> cases timely <;> decide

end Talmud.SharonJugsAndSourWine
