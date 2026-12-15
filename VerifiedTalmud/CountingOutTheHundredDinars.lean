import VerifiedTalmud.Catalog
/-! 8a:20–22. Rav Ashi: while he counts, her mind is on the whole hundred; the numbers are dinars counted and the total promised. Rav Pappa: one that is spent only with difficulty; the flag says it can be spent at all, otherwise it is like copper. -/
namespace Talmud.CountingOutTheHundredDinars
open Catalog

def paragraph20 : List String := ["רב", "אשי", "אמר", "מונה", "והולך", "שאני", "דדעתה", "אכוליה"]
def paragraph21 : List String := ["האי", "דינר", "של", "נחשת", "היכי", "דמי", "אי", "דידעה", "ביה", "הא", "סברה", "וקבלה", "לא", "צריכא", "דיהביה", "ניהליה", "בליליא", "אי", "נמי", "דאשתכח", "ליה", "ביני", "זוזי"]
def paragraph22 : List String := ["האי", "דינר", "רע", "היכי", "דמי", "אי", "דלא", "נפיק", "היינו", "דינר", "של", "נחשת", "אמר", "רב", "פפא", "כגון", "דנפיק", "על", "ידי", "הדחק:"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev mayRetract (counted total : Nat) : Bool := decide (counted < total)
abbrev badDinarValid (p : Person) (spendable : Bool) : Bool := p = «rav-pappa» && spendable

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rav-pappa» then decide ((words.drop 44).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c t : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 3).take 5 = ["מונה", "והולך", "שאני", "דדעתה", "אכוליה"]) ∧
    (c < t → mayRetract c t = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [mayRetract]
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 43).take 7 = ["אמר", "רב", "פפא", "כגון", "דנפיק", "על", "ידי"]) ∧
    (badDinarValid «rav-pappa» a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CountingOutTheHundredDinars
