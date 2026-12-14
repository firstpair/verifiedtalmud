import VerifiedTalmud.Catalog
/-! 13a:12–14. Its name makes it untithed; the heave of the tithe is owed until it is separated. The flags mark the naming and the separation. Rava: a penalty for taking the tithe early; the flags mark early taking and the penalty. -/
namespace Talmud.FirstTitheTakenEarly
open Catalog

def paragraph12 : List String := ["וכדר'", "אבהו", "א\"ר", "שמעון", "בן", "לקיש", "דאמר", "רבי", "אבהו", "אמר", "רבי", "שמעון", "בן", "לקיש", "מעשר", "ראשון", "שהקדימו", "בשבלין"]
def paragraph13 : List String := ["שמו", "טובלו", "לתרומת", "מעשר"]
def paragraph14 : List String := ["כותש", "למה", "לי", "לימא", "ליה", "כי", "היכי", "דיהבו", "לי", "הכי", "יהיבנא", "לך", "אמר", "רבא", "קנסא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev owesHeaveOfTithe (named separated : Bool) := named && !separated
abbrev mustPound (tookEarly penalty : Bool) := tookEarly && penalty

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 3 = ["אבהו", "אמר", "רבי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 4 = ["שמעון", "בן", "לקיש", "מעשר"]) else
  if p = «rava» then decide ((words.drop 35).take 2 = ["רבא", "קנסא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["שמו", "טובלו", "לתרומת", "מעשר"]) ∧
    (owesHeaveOfTithe true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 3 = ["אמר", "רבא", "קנסא"]) ∧
    (mustPound true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FirstTitheTakenEarly
