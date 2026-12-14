import VerifiedTalmud.Catalog
/-! 2b:16–17. The first number is how many commandments were kept, the second how many were accepted. God asks where they kept the seven commandments they accepted; keeping none, they have no claim. Rav Yosef teaches that God saw the seven commandments the descendants of Noah accepted and did not keep; with fewer than seven kept there is no claim. -/
namespace Talmud.SevenCommandmentsTheNationsDidNotKeep
open Catalog

def paragraph16 : List String := ["מיד", "אומר", "להם", "הקב\"ה", "הראשונות", "ישמיעונו", "שנא'", "(ישעיהו", "מג,", "ט)", "וראשונות", "ישמיענו", "שבע", "מצות", "שקיבלתם", "היכן", "קיימתם"]
def paragraph17 : List String := ["ומנלן", "דלא", "קיימום", "דתני", "רב", "יוסף", "(חבקוק", "ג,", "ו)", "עמד", "וימודד", "ארץ", "ראה", "ויתר", "גוים", "מאי", "ראה", "ראה", "ז'", "מצות", "שקבלו", "עליהן", "בני", "נח", "ולא", "קיימום", "כיון", "שלא", "קיימום", "עמד", "והתירן", "להן", "איתגורי", "איתגור", "א\"כ", "מצינו", "חוטא", "נשכר"]

def words : List String := paragraph16 ++ paragraph17
abbrev canClaim (kept accepted : Nat) : Bool := decide (kept = accepted)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 3 = ["דתני", "רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 5 = ["שבע", "מצות", "שקיבלתם", "היכן", "קיימתם"]) ∧
    (canClaim 0 7 = false ∧ canClaim 7 7 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 34).take 9 = ["ראה", "ז'", "מצות", "שקבלו", "עליהן", "בני", "נח", "ולא", "קיימום"]) ∧
    (k < 7 → canClaim k 7 = false) := by
  refine ⟨by decide, ?_⟩
  intro hk
  simp [canClaim]
  omega

end Talmud.SevenCommandmentsTheNationsDidNotKeep
