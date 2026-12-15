import VerifiedTalmud.Catalog
/-! 89b:3–4. First flag: it was separated from the inferior for the good; second: the verse speaks of bearing sin for it. Sin is borne only for something sanctified, so it is teruma. First flag: impure teruma was separated for pure; second: the rabbinic decree applies. On Rav Ḥisda’s view even the separated measure reverts to untithed status, which Rabba challenges. -/
namespace Talmud.RabbaAsksRavHisdaAboutTheRevertedHeap
open Catalog

def paragraph3 : List String := ["ואם", "אין", "קדוש", "נשיאות", "חטא", "למה", "מיכן", "לתורם", "מן", "הרעה", "על", "היפה", "שתרומתו", "תרומה"]
def paragraph4 : List String := ["א\"ל", "רבה", "לרב", "חסדא", "לדידך", "דאמרת", "לא", "עשה", "ולא", "כלום", "כל", "עיקר", "דאפי'", "ההוא", "גריוא", "הדר", "לטיבליה", "מ\"ט", "גזירה", "דלמא", "פשע", "ולא", "מפריש", "מי", "איכא", "מידי", "דמדאורייתא", "הוי", "תרומה", "ומשום", "דלמא", "פשע", "אפקוה", "רבנן", "לחולין", "וכי", "ב\"ד", "מתנין", "לעקור", "דבר", "מן", "התורה"]

def words : List String := paragraph3 ++ paragraph4
abbrev isTeruma (fromInferior sinBorne : Bool) : Bool := !fromInferior || sinBorne
abbrev hisdaReverts (separatedImpure decree : Bool) : Bool := separatedImpure && decree

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 15).take 1 = ["רבה"]) else
  if p = «rav-chisda» then decide ((words.drop 16).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 6 = ["ואם", "אין", "קדוש", "נשיאות", "חטא", "למה"]) ∧
    (isTeruma true true = true ∧ isTeruma false s = true ∧ isTeruma true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 27).take 4 = ["ההוא", "גריוא", "הדר", "לטיבליה"]) ∧
    (hisdaReverts true true = true ∧ hisdaReverts s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbaAsksRavHisdaAboutTheRevertedHeap
