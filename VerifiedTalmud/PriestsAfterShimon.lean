import VerifiedTalmud.Catalog
/-! 109b:12. Shimon HaTzaddik is identified in 109b:10. Count the start as elapsed day zero and represent the seven days as a completed interval. Use the end of that interval as the boundary for withholding the explicit Name. The text supplies sequence, without a precise calendar date. -/
namespace Talmud.PriestsAfterShimon
open Catalog

def words : List String := ["לאחר", "הרגל", "חלה", "שבעת", "ימים", "ומת", "ונמנעו", "אחיו", "הכהנים", "מלברך", "בשם"]

def context109bp10 : List String := ["תניא", "כמאן", "דאמר", "בית", "חוניו", "לאו", "עבודת", "כוכבים", "הוא", "דתניא", "אותה", "שנה", "שמת", "שמעון", "הצדיק", "אמר", "להן", "שנה", "זו", "הוא", "מת", "אמרו", "לו", "מנין", "אתה", "יודע"]
def afterInterval (start : Nat) := start + 7
def withheldName (start day : Nat) := decide (afterInterval start ≤ day)
def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((context109bp10.drop 13).take 2 = ["שמעון", "הצדיק"]) else
  false

theorem textualCase (start : Nat) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 0).take 6 = ["לאחר", "הרגל", "חלה", "שבעת", "ימים", "ומת"]) ∧
    (afterInterval start - start = 7) := by
  refine ⟨by decide, ?_⟩
  simp [afterInterval]

theorem consequence (start : Nat) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 6).take 5 = ["ונמנעו", "אחיו", "הכהנים", "מלברך", "בשם"]) ∧
    (withheldName start (start+6) = false ∧ withheldName start (start+7) = true) := by
  refine ⟨by decide, ?_⟩
  simp [withheldName, afterInterval]

end Talmud.PriestsAfterShimon
