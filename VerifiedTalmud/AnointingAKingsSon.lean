import VerifiedTalmud.Catalog
/-! 5b:4. The second flag marks a contested succession, as with Solomon, Joash and Jehoahaz. Jehoiakim was two years older than his brother. -/
namespace Talmud.AnointingAKingsSon
open Catalog

def words : List String := ["ובו", "נמשחו", "כהנים", "גדולים", "ומלכים", "ואפי'", "כהן", "גדול", "בן", "כ\"ג", "טעון", "משיחה", "ואין", "מושחין", "מלך", "בן", "מלך", "ואם", "תאמר", "מפני", "מה", "משחו", "את", "שלמה", "מפני", "מחלוקת", "אדוניה", "ואת", "יהואש", "מפני", "עתליה", "ואת", "יהואחז", "מפני", "יהויקים", "אחיו", "שהיה", "גדול", "מאחיו", "שתי", "שנים"]

abbrev anointed (kingSonOfKing disputed : Bool) := !kingSonOfKing || disputed

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 23).take 1 = ["שלמה"]) else
  if p = «adoniah» then decide ((words.drop 26).take 1 = ["אדוניה"]) else
  if p = «joash-(king-of-judah)» then decide ((words.drop 28).take 1 = ["יהואש"]) else
  if p = «athaliah» then decide ((words.drop 30).take 1 = ["עתליה"]) else
  if p = «jehoahaz-of-judah» then decide ((words.drop 32).take 1 = ["יהואחז"]) else
  if p = «jehoiakim» then decide ((words.drop 34).take 1 = ["יהויקים"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «king-solomon» = true ∧
     inPassage «adoniah» = true ∧
     inPassage «joash-(king-of-judah)» = true ∧
     inPassage «athaliah» = true ∧
     inPassage «jehoahaz-of-judah» = true ∧
     inPassage «jehoiakim» = true ∧
     (words.drop 12).take 5 = ["ואין", "מושחין", "מלך", "בן", "מלך"]) ∧
    (anointed true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (older younger : Nat) :
    (inPassage «king-solomon» = true ∧
     inPassage «adoniah» = true ∧
     inPassage «joash-(king-of-judah)» = true ∧
     inPassage «athaliah» = true ∧
     inPassage «jehoahaz-of-judah» = true ∧
     inPassage «jehoiakim» = true ∧
     (words.drop 36).take 5 = ["שהיה", "גדול", "מאחיו", "שתי", "שנים"]) ∧
    (older = younger + 2 → younger < older ∧ older - younger = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AnointingAKingsSon
