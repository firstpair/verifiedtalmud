import VerifiedTalmud.Catalog
/-! 52b:12. Read the word portion as entitlement after slaughter. Rabbi Yosei HaGelili’s ownership premise for living lesser offerings then cannot supply personal title to this portion in either class. The same formula is repeated in the ensuing report. On the proposed resolution a broader reading would add personal ownership of lesser offerings even after slaughter, precisely the case where timing matters. -/
namespace Talmud.BetrothalWithASacrificialPortion
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "המקדש", "בחלקו", "בין", "קדשי", "קדשים", "ובין", "קדשים", "קלים", "לא", "קידש", "ש\"מ"]

def context52bp11 : List String := ["אפי'", "תימא", "ר'", "יוסי", "הגלילי", "כי", "קאמר", "ר'", "יוסי", "הגלילי", "מחיים", "אבל", "לאחר", "שחיטה", "לא", "מאי", "טעמא", "כי", "קא", "זכו", "משלחן", "גבוה", "קא", "זכו"]
def context52bp13 : List String := ["תנו", "רבנן", "לאחר", "פטירתו", "של", "ר'", "מאיר", "אמר", "להם", "רבי", "יהודה", "לתלמידיו", "אל", "יכנסו", "תלמידי", "רבי", "מאיר", "לכאן", "מפני", "שקנתרנים", "הם", "ולא", "ללמוד", "תורה", "הם", "באים", "אלא", "לקפחני", "בהלכות", "הם", "באים", "דחק", "סומכוס", "ונכנס", "אמר", "להם", "כך", "שנה", "לי", "ר'", "מאיר", "המקדש", "בחלקו", "בין", "קדשי", "קדשים", "ובין", "קדשים", "קלים", "לא", "קידש"]
def own (lesser alive : Bool) := lesser && alive
def portion (alive : Bool) := !alive
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((context52bp11.drop 2).take 3 = ["ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase (lesser alive : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 2 = ["המקדש", "בחלקו"] ∧
     (words.drop 5).take 8 = ["בין", "קדשי", "קדשים", "ובין", "קדשים", "קלים", "לא", "קידש"]) ∧
    (((context52bp11.drop 10).take 5 = ["מחיים", "אבל", "לאחר", "שחיטה", "לא"] ∧ (context52bp11.drop 20).take 4 = ["משלחן", "גבוה", "קא", "זכו"]) ∧ (portion alive = true → own lesser alive = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases lesser <;> cases alive <;> decide

theorem consequence (lesser alive : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 2 = ["המקדש", "בחלקו"]) ∧
    (((context52bp11.drop 10).take 5 = ["מחיים", "אבל", "לאחר", "שחיטה", "לא"] ∧ (context52bp13.drop 41).take 10 = ["המקדש", "בחלקו", "בין", "קדשי", "קדשים", "ובין", "קדשים", "קלים", "לא", "קידש"]) ∧ (own lesser alive ≠ lesser ↔ lesser = true ∧ portion alive = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases lesser <;> cases alive <;> decide

end Talmud.BetrothalWithASacrificialPortion
