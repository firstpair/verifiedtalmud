import VerifiedTalmud.Catalog
/-! 101b:2–3. The first flag marks Manasseh’s distress, the second his humbling himself in prayer. Only suffering brought him to it, so suffering is precious. The baraita lists three: Cain, Esau and Manasseh. -/
namespace Talmud.ThreeWhoCameWithADemand
open Catalog

def paragraph2 : List String := ["וכתיב", "(דברי", "הימים", "ב", "לג,", "יב)", "ובהיצר", "לו", "חילה", "את", "פני", "ה'", "אלהיו", "ויכנע", "מאד", "מלפני", "(ה')", "אלהי", "אבותיו", "ויתפלל", "אליו", "ויעתר", "לו", "וישמע", "תחינתו", "וישיבהו", "ירושלים", "למלכותו", "וידע", "מנשה", "כי", "ה'", "הוא", "האלהים", "הא", "למדת", "שחביבין", "יסורין"]
def paragraph3 : List String := ["ת\"ר", "שלשה", "באו", "בעלילה", "אלו", "הן", "קין", "עשו", "ומנשה", "קין", "דכתיב", "(בראשית", "ד,", "יג)", "גדול", "עוני", "מנשוא", "אמר", "לפניו", "רבונו", "של", "עולם", "כלום", "גדול", "עוני", "מששים", "ריבוא", "שעתידין", "לחטוא", "לפניך", "ואתה", "סולח", "להם", "עשו", "דכתיב", "(בראשית", "כז,", "לח)", "הברכה", "אחת", "היא", "לך", "אבי", "מנשה", "בתחילה", "קרא", "לאלוהות", "הרבה", "ולבסוף", "קרא", "לאלהי", "אבותיו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev returned (distressed humbled : Bool) : Bool := distressed && humbled
abbrev withDemand (p : Person) : Bool := p = «cain» || p = «esau» || p = «menasseh-(king-of-judah)»

def inPassage (p : Person) : Bool :=
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 28).take 2 = ["וידע", "מנשה"]) else
  if p = «cain» then decide ((words.drop 44).take 2 = ["קין", "עשו"]) else
  if p = «esau» then decide ((words.drop 45).take 2 = ["עשו", "ומנשה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «cain» = true ∧
     inPassage «esau» = true ∧
     (words.drop 34).take 4 = ["הא", "למדת", "שחביבין", "יסורין"]) ∧
    (returned d true = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «cain» = true ∧
     inPassage «esau» = true ∧
     (words.drop 39).take 8 = ["שלשה", "באו", "בעלילה", "אלו", "הן", "קין", "עשו", "ומנשה"]) ∧
    (withDemand «cain» = true ∧ withDemand «esau» = true ∧ withDemand «menasseh-(king-of-judah)» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeWhoCameWithADemand
