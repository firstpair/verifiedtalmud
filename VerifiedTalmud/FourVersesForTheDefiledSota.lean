import VerifiedTalmud.Catalog
/-! 29a:1–2. First flag: her infidelity is uncertain; second: the Torah treats the uncertain zona as a certain one. Since the doubt is treated as certain, she is forbidden. For Rabbi Akiva there are four: one each for the husband, the paramour, the priesthood and teruma. -/
namespace Talmud.FourVersesForTheDefiledSota
open Catalog

def paragraph1 : List String := ["שהרי", "עשה", "בה", "ספק", "זונה", "כזונה", "תרומה", "נמי", "לא", "תיבעי", "קרא", "שהרי", "עשה", "בה", "ספק", "זונה", "כזונה"]
def paragraph2 : List String := ["אלא", "לר'", "עקיבא", "ארבעה", "קראי", "כתיבי", "חד", "לבעל", "וחד", "לבועל", "וחד", "לכהונה", "וחד", "לתרומה"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden (uncertain treatedAsCertain : Bool) : Bool := !uncertain || treatedAsCertain
abbrev akivaVerses : Nat := 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 18).take 2 = ["לר'", "עקיבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 6 = ["שהרי", "עשה", "בה", "ספק", "זונה", "כזונה"]) ∧
    (forbidden true true = true ∧ forbidden false t = true ∧ forbidden true false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 11 = ["ארבעה", "קראי", "כתיבי", "חד", "לבעל", "וחד", "לבועל", "וחד", "לכהונה", "וחד", "לתרומה"]) ∧
    (akivaVerses = 4 ∧ akivaVerses = 1 + 1 + 1 + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourVersesForTheDefiledSota
