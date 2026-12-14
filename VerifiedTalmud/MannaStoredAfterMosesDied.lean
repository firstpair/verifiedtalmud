import VerifiedTalmud.Catalog
/-! 38a:3–4. The number names the source: 1 manna falling, 2 manna stored in their vessels, 0 none. Moses died on 7 Adar and the manna stopped falling; they used what was stored until 16 Nisan. The first flag marks manna itself, the second the cakes brought out of Egypt. The thirty days are counted because the cakes from Egypt tasted of manna. -/
namespace Talmud.MannaStoredAfterMosesDied
open Catalog

def paragraph3 : List String := ["דכתיב", "(שמות", "טז,", "לה)", "ובני", "ישראל", "אכלו", "את", "המן", "ארבעים", "שנה", "עד", "בואם", "אל", "ארץ", "נושבת", "את", "המן", "אכלו", "עד", "בואם", "אל", "קצה", "ארץ", "כנען", "אי", "אפשר", "לומר", "עד", "בואם", "אל", "ארץ", "נושבת", "שכבר", "נאמר", "אל", "קצה", "ארץ", "כנען", "וא\"א", "לומר", "אל", "קצה", "ארץ", "כנען", "שהרי", "כבר", "נאמר", "עד", "בואם", "אל", "ארץ", "נושבת", "הא", "כיצד", "בשבעה", "באדר", "מת", "משה", "ופסק", "מן", "מלירד", "והיו", "מסתפקין", "ממן", "שבכליהם", "עד", "ששה", "עשר", "בניסן"]
def paragraph4 : List String := ["תניא", "אידך", "ובני", "ישראל", "אכלו", "את", "המן", "ארבעים", "שנה", "וכי", "ארבעים", "שנה", "אכלו", "והלא", "ארבעים", "שנה", "חסר", "שלשים", "יום", "אכלו", "אלא", "לומר", "לך", "עוגות", "שהוציאו", "ממצרים", "טעמו", "בהם", "טעם", "מן"]

def words : List String := paragraph3 ++ paragraph4
abbrev mannaSource (mosesAlive storedLeft : Bool) : Nat := if mosesAlive then 1 else if storedLeft then 2 else 0
abbrev tastedManna (manna egyptCakes : Bool) := manna || egyptCakes

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 57).take 2 = ["מת", "משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 55).take 4 = ["בשבעה", "באדר", "מת", "משה"]) ∧
    (mannaSource true false = 1 ∧ mannaSource false true = 2 ∧ mannaSource false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 93).take 7 = ["עוגות", "שהוציאו", "ממצרים", "טעמו", "בהם", "טעם", "מן"]) ∧
    (tastedManna false true = true ∧ tastedManna false false = false ∧ tastedManna true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MannaStoredAfterMosesDied
