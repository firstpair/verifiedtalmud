import VerifiedTalmud.Catalog
/-! 125b:1. Use the death order in the report. If the daughter dies first the husband claims through her. Compare Rav Huna’s inclusion of heirs of heirs with Rav Anan’s narrower construction, before asking about prospective property. The response in paragraph 3 denies the husband property still merely prospective at his wife’s death. For the stated order, even the wider reading of the gift can coexist with denial under that separate test. -/
namespace Talmud.DaughterPredeceasesGrandmother
open Catalog

def words : List String := ["נכסי", "לסבתא", "ובתרה", "לירתאי", "הויא", "ליה", "ברתא", "דהוה", "נסיבא", "שכיבא", "בחיי", "בעלה", "ובחיי", "סבתא", "בתר", "דשכיבא", "סבתא", "אתא", "בעל", "קא", "תבע"]

def context125bp2 : List String := ["אמר", "רב", "הונא", "לירתי", "ואפי'", "לירתי", "ירתי", "ורב", "ענן", "אמר", "לירתי", "ולא", "לירתי", "ירתי"]
def context125bp3 : List String := ["שלחו", "מתם", "הלכתא", "כוותיה", "דרב", "ענן", "ולאו", "מטעמיה", "הלכת'", "כוותיה", "דרב", "ענן", "דבעל", "לא", "ירית", "ולאו", "מטעמיה", "דאילו", "רב", "ענן", "סבר", "אע\"ג", "דהוה", "לי'", "ברא", "לברתיה", "לא", "ירית", "ולא", "היא", "דאילו", "הוה", "ליה", "ברא", "לברתיה", "ודאי", "ירית", "ובעל", "היינו", "טעמא", "דלא", "ירית", "משום", "דהוה", "ליה", "ראוי", "ואין", "הבעל", "נוטל", "בראוי", "כבמוחזק"]
def viaHeir (broad : Bool) (daughter grandmother : Nat) :=
  grandmother < daughter ∨ broad = true
def husband (daughter grandmother : Nat) := grandmother < daughter
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context125bp2.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-anan» then decide ((context125bp2.drop 7).take 2 = ["ורב", "ענן"]) else
  false

theorem textualCase (d g : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-anan» = true ∧
     (words.drop 0).take 4 = ["נכסי", "לסבתא", "ובתרה", "לירתאי"] ∧
     (words.drop 9).take 5 = ["שכיבא", "בחיי", "בעלה", "ובחיי", "סבתא"]) ∧
    (d < g → viaHeir true d g ∧ ¬ viaHeir false d g) := by
  refine ⟨by decide, ?_⟩
  unfold viaHeir; simp; omega

theorem consequence (d g : Nat) :
    (inPassage «rav-anan» = true ∧
     (words.drop 14).take 7 = ["בתר", "דשכיבא", "סבתא", "אתא", "בעל", "קא", "תבע"]) ∧
    (((context125bp3.drop 42).take 9 = ["משום", "דהוה", "ליה", "ראוי", "ואין", "הבעל", "נוטל", "בראוי", "כבמוחזק"]) ∧ (d < g → viaHeir true d g ∧ ¬ husband d g)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold viaHeir husband; simp; omega

end Talmud.DaughterPredeceasesGrandmother
