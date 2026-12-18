import VerifiedTalmud.Catalog
/-! 14b:10–11. Use a separate pair of permissions per place. The only incompatible combination allows sale while forbidding seclusion. In a binary permission model it gives the contrapositive. Seclusion without sale permission remains logically possible under the two clauses alone. -/
namespace Talmud.RavOnLocalPermissionForSaleAndSeclusion
open Catalog

def paragraph10 : List String := ["גמ׳", "למימרא", "דאיסורא", "ליכא", "מנהגא", "הוא", "דאיכא", "היכא", "דנהיג", "איסור", "נהוג", "היכא", "דנהיג", "היתר", "נהוג"]
def paragraph11 : List String := ["ורמינהי", "אין", "מעמידין", "בהמה", "בפונדקאות", "של", "עובדי", "כוכבים", "מפני", "שחשודין", "על", "הרביעה", "אמר", "רב", "מקום", "שהתירו", "למכור", "התירו", "לייחד", "מקום", "שאסרו", "לייחד", "אסרו", "למכור"]

def words : List String := paragraph10 ++ paragraph11
abbrev compatible1378 (sale alone : Bool) := !sale || alone

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 28).take 1 = ["רב"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 8 = ["היכא", "דנהיג", "איסור", "נהוג", "היכא", "דנהיג", "היתר", "נהוג"] ∧
     (words.drop 29).take 5 = ["מקום", "שהתירו", "למכור", "התירו", "לייחד"]) ∧
    (compatible1378 s a = false ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (s a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 34).take 5 = ["מקום", "שאסרו", "לייחד", "אסרו", "למכור"]) ∧
    ((compatible1378 s a = true ↔ (a = false → s = false)) ∧ compatible1378 false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.RavOnLocalPermissionForSaleAndSeclusion
