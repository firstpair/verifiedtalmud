import VerifiedTalmud.Catalog
/-! 25b:8–9. A daughter exempts the widow from levirate marriage and is displaced by a son in the stated inheritance comparison. Apply the proposed exclusion to a person treated as an outsider in the presence of a son. -/
namespace Talmud.TheDaughterRedeemingHerFathersField
open Catalog

def paragraph8 : List String := ["בעי", "רבה", "בר", "אבוה", "בת", "מהו", "שתעמיד", "שדה", "לאביה", "כיון", "דלענין", "יבום", "בן", "ובת", "כי", "הדדי", "פטרי", "מוקמה", "או", "דילמא", "כיון", "דלענין", "נחלה", "בת", "במקום", "בן", "כי", "אחר", "דמיא", "לא", "מוקמה"]
def paragraph9 : List String := ["ת\"ש", "דתנא", "דבי", "ר'", "ישמעאל", "כל", "שהוא", "אחר", "במקום", "בן", "והא", "נמי", "במקום", "בן", "כי", "אחר", "דמיא"]

def words : List String := paragraph8 ++ paragraph9
abbrev preserves (exempts displaced useInheritance : Bool) := if useInheritance then !displaced else exempts

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 1).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 34).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 9 = ["בעי", "רבה", "בר", "אבוה", "בת", "מהו", "שתעמיד", "שדה", "לאביה"] ∧
     (words.drop 10).take 7 = ["דלענין", "יבום", "בן", "ובת", "כי", "הדדי", "פטרי"] ∧
     (words.drop 21).take 8 = ["דלענין", "נחלה", "בת", "במקום", "בן", "כי", "אחר", "דמיא"]) ∧
    (preserves true true false = true ∧ preserves true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 32).take 9 = ["דתנא", "דבי", "ר'", "ישמעאל", "כל", "שהוא", "אחר", "במקום", "בן"] ∧
     (words.drop 41).take 7 = ["והא", "נמי", "במקום", "בן", "כי", "אחר", "דמיא"]) ∧
    (preserves e true true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheDaughterRedeemingHerFathersField
