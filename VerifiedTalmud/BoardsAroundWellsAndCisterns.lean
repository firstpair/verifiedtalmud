import VerifiedTalmud.Catalog
/-! 22b:20–22. The first flag marks public ownership, the second spring water, the third Rabbi Yehuda ben Bava’s view. A private cistern has neither, so Rabbi Akiva requires a full partition ten handbreadths high. Only for a public well, which is both public and of spring water. -/
namespace Talmud.BoardsAroundWellsAndCisterns
open Catalog

def paragraph20 : List String := ["מתני׳", "אחד", "בור", "הרבים", "ובאר", "הרבים", "ובאר", "היחיד", "עושין", "להן", "פסין", "אבל"]
def paragraph21 : List String := ["לבור", "היחיד", "עושין", "לו", "מחיצה", "גבוה", "י'", "טפחים", "דברי", "ר'", "עקיבא"]
def paragraph22 : List String := ["ר'", "יהודה", "בן", "בבא", "אומר", "אין", "עושין", "פסין", "אלא", "לבאר", "הרבים", "בלבד", "ולשאר", "עושין", "חגורה", "גבוה", "עשרה", "טפחים:"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev boardsSuffice (publicOwned spring : Bool) (followsBenBava : Bool) : Bool := if followsBenBava then publicOwned && spring else publicOwned || spring

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 20).take 3 = ["דברי", "ר'", "עקיבא"]) else
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 23).take 5 = ["ר'", "יהודה", "בן", "בבא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 12).take 6 = ["לבור", "היחיד", "עושין", "לו", "מחיצה", "גבוה"]) ∧
    (boardsSuffice false false false = false ∧ boardsSuffice false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 28).take 7 = ["אין", "עושין", "פסין", "אלא", "לבאר", "הרבים", "בלבד"]) ∧
    (boardsSuffice true true true = true ∧ boardsSuffice true false true = false ∧ boardsSuffice false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoardsAroundWellsAndCisterns
