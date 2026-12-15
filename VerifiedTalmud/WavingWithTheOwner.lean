import VerifiedTalmud.Catalog
/-! 19a:9–11. The first flag marks “hand” in the sota passage (“from the woman’s hand”), the second “hand” in the peace offering (“his own hands shall bring”); with both the verbal analogy applies. Rabbi Elazar is taken as Rabbi Elazar ben Pedat, who asked Rabbi Yoshiya of his generation; that Amora Rabbi Yoshiya is left unnamed, since the catalog’s Rabbi Yoshiya is the Tanna. The priest places his hand beneath the owner’s hands and waves; the first flag marks the priest’s waving, the second the owner’s, and the waving requires both. -/
namespace Talmud.WavingWithTheOwner
open Catalog

def paragraph9 : List String := ["גמ׳", "אמר", "ליה", "רבי", "אלעזר", "לרבי", "יאשיה", "דדריה", "לא", "תיתב", "אכרעך", "עד", "דמפרשת", "לה", "להא", "מילתא", "מנין", "למנחת", "סוטה", "שטעונה", "תנופה", "מנא", "לן", "והניף", "כתיב", "בה", "בבעלים", "מנלן"]
def paragraph10 : List String := ["אתיא", "יד", "יד", "משלמים", "כתיב", "הכא", "(במדבר", "ה,", "כה)", "ולקח", "הכהן", "מיד", "האשה", "וכתיב", "התם", "(ויקרא", "ז,", "ל)", "ידיו", "תביאנה"]
def paragraph11 : List String := ["מה", "כאן", "כהן", "אף", "להלן", "כהן", "ומה", "להלן", "בעלים", "אף", "כאן", "בעלים", "הא", "כיצד", "מניח", "ידו", "תחת", "ידי", "הבעלים", "ומניף"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev wavedByBoth (priestWaves ownerWaves : Bool) := priestWaves && ownerWaves
abbrev analogyHolds (handHere handThere : Bool) := handHere && handThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 28).take 4 = ["אתיא", "יד", "יד", "משלמים"]) ∧
    (analogyHolds true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 62).take 6 = ["מניח", "ידו", "תחת", "ידי", "הבעלים", "ומניף"]) ∧
    (wavedByBoth true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WavingWithTheOwner
