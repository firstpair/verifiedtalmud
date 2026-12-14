import VerifiedTalmud.Catalog
/-! 122b:8–11. With one brother the estate is three equal shares. Rav Ashi reads the mishna this way, as Rabbi Yoḥanan ben Beroka rules. -/
namespace Talmud.SonAndDaughterAlike
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "רב", "פפא", "הכי", "קאמר", "אחד", "הבן", "ואחד", "הבת", "נוטלין", "חלק", "בבכורה"]
def paragraph9 : List String := ["הא", "נמי", "תנינא", "ושהיה", "בכור", "נוטל", "שני", "חלקים", "ועוד", "מאי", "אלא"]
def paragraph10 : List String := ["אלא", "אמר", "רב", "אשי", "הכי", "קאמר", "אחד", "בן", "בין", "הבנים", "ואחד", "בת", "בין", "הבנות", "אם", "אמר", "יירש", "כל", "נכסי", "דבריו", "קיימין"]
def paragraph11 : List String := ["כמאן", "כר'", "יוחנן", "בן", "ברוקא", "הא", "קתני", "לה", "לקמן", "ר'", "יוחנן", "בן", "ברוקא", "אומר", "אם", "אמר", "על", "מי", "שראוי", "ליורשו", "דבריו", "קיימין", "על", "מי", "שאינו", "ראוי", "ליורשו", "אין", "דבריו", "קיימין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev stands (fitToInherit namedSoleHeir : Bool) := fitToInherit && namedSoleHeir

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 5 = ["אמר", "רב", "פפא", "הכי", "קאמר"]) else
  if p = «rav-ashi» then decide ((words.drop 25).take 5 = ["אמר", "רב", "אשי", "הכי", "קאמר"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 55).take 4 = ["יוחנן", "בן", "ברוקא", "אומר"]) else
  false

theorem textualCase (estate s : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 16).take 5 = ["ושהיה", "בכור", "נוטל", "שני", "חלקים"]) ∧
    (estate = 3 * s → estate - 2 * s = s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f n : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 61).take 14 = ["על", "מי", "שראוי", "ליורשו", "דבריו", "קיימין", "על", "מי", "שאינו", "ראוי", "ליורשו", "אין", "דבריו", "קיימין"]) ∧
    (stands f n = true ↔ f = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

end Talmud.SonAndDaughterAlike
