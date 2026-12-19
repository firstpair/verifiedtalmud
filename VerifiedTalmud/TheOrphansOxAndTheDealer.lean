import VerifiedTalmud.Catalog
/-! 42b:5–9. Rami bar Ḥama’s ox cannot eat. Assume the steward’s ordinary delegation to a herdsman. Apply the paid keeper’s duty of observation explained in the next line, so mere placement of food leaves a separate question. Refund the purchase price to the orphans. In the final branch the intermediary who resold the ox swears ignorance. The herdsman’s remaining payment uses the discounted meat value. Assume that amount is positive and below the price. -/
namespace Talmud.TheOrphansOxAndTheDealer
open Catalog

def paragraph5 : List String := ["ההוא", "אפוטרופא", "דיתמי", "דזבן", "להו", "תורא", "ליתמי", "ומסריה", "לבקרא", "לא", "הוו", "ליה", "ככי", "ושיני", "למיכל", "ומית", "אמר", "רמי", "בר", "חמא", "היכי", "נדיינו", "דייני", "להאי", "דינא"]
def paragraph6 : List String := ["נימא", "ליה", "לאפוטרופא", "זיל", "שלים", "אמר", "אנא", "לבקרא", "מסרתיה"]
def paragraph7 : List String := ["נימא", "ליה", "לבקרא", "זיל", "שלים", "אמר", "אנא", "בהדי", "תורי", "אוקימתיה", "אוכלא", "שדאי", "ליה", "לא", "הוה", "ידעינן", "דלא", "אכל"]
def paragraph8 : List String := ["מכדי", "בקרא", "שומר", "שכר", "דיתמי", "הוא", "איבעי", "ליה", "לעיוני", "אי", "איכא", "פסידא", "דיתמי", "הכי", "נמי", "והכא", "במאי", "עסקינן", "דליכא", "פסידא", "דיתמי", "דאשכחוהו", "למריה", "דתורא", "ושקול", "יתמי", "זוזי", "מיניה"]
def paragraph9 : List String := ["אלא", "מאן", "קא", "טעין", "מריה", "דתורא", "קטעין", "איבעי", "ליה", "לאודוען", "מאי", "מודעינן", "ליה", "מידע", "ידע", "דמקח", "טעות", "הוי", "בספסירא", "דזבן", "מהכא", "ומזבין", "להכא", "הלכך", "מישתבע", "איהו", "דלא", "הוה", "ידע", "ומשלם", "בקרא", "דמי", "בשר", "בזול"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context42bp5 : List String := ["ההוא", "אפוטרופא", "דיתמי", "דזבן", "להו", "תורא", "ליתמי", "ומסריה", "לבקרא", "לא", "הוו", "ליה", "ככי", "ושיני", "למיכל", "ומית", "אמר", "רמי", "בר", "חמא", "היכי", "נדיינו", "דייני", "להאי", "דינא"]
def answers (delegated supplied inspected : Bool) :=
  (delegated, supplied && inspected)
def losses (paid refund : Nat) (dealerSwears : Bool) (cheap : Nat) :=
  (paid - refund, if dealerSwears then cheap else 0)
def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context42bp5.drop 17).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 9).take 7 = ["לא", "הוו", "ליה", "ככי", "ושיני", "למיכל", "ומית"] ∧
     (words.drop 31).take 3 = ["אנא", "לבקרא", "מסרתיה"] ∧
     (words.drop 44).take 3 = ["אוכלא", "שדאי", "ליה"]) ∧
    (answers true s false = (true, false) ∧ answers true true i = (true, i)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (c p : Nat) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 58).take 3 = ["איבעי", "ליה", "לעיוני"] ∧
     (words.drop 76).take 4 = ["ושקול", "יתמי", "זוזי", "מיניה"] ∧
     (words.drop 98).take 5 = ["בספסירא", "דזבן", "מהכא", "ומזבין", "להכא"] ∧
     (words.drop 111).take 3 = ["דמי", "בשר", "בזול"]) ∧
    (0 < c → c < p → (losses p p true c).1 = 0 ∧ (losses p p true c).2 < p ∧ 0 < (losses p p true c).2) := by
  refine ⟨by decide, ?_⟩
  simp [losses] <;> omega

end Talmud.TheOrphansOxAndTheDealer
