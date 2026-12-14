import VerifiedTalmud.Catalog
/-! 51a:3–5. The flag marks a person offering alone. The flag marks the second Pesaḥ. -/
namespace Talmud.PaschalOfferingForOneAlone
open Catalog

def paragraph3 : List String := ["ולרב", "ששת", "אדמוקים", "לה", "באילו", "של", "אהרן", "לוקמה", "בפסח", "דדוחה", "את", "השבת", "ואת", "הטומאה", "ועושה", "תמורה", "דקרבן", "יחיד", "הוא", "קסבר", "אין", "שוחטין", "הפסח", "על", "היחיד"]
def paragraph4 : List String := ["ונוקמיה", "בפסח", "שני", "מי", "דחי", "טומאה"]
def paragraph5 : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "יהושע", "לרבא", "ותנא", "מ\"ש", "פסח", "דקרי", "ליה", "קרבן", "יחיד", "ומ\"ש", "חגיגה", "דקרי", "לה", "קרבן", "ציבור", "אי", "משום", "דאתי", "בכנופיא", "פסח", "נמי", "אתי", "בכנופיא", "איכא", "פסח", "שני", "דלא", "אתי", "בכנופיא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev slaughtered (alone : Bool) := !alone
abbrev inAssembly (secondPesach : Bool) := !secondPesach

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 2 = ["ולרב", "ששת"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 33).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rava» then decide ((words.drop 38).take 1 = ["לרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 5 = ["אין", "שוחטין", "הפסח", "על", "היחיד"]) ∧
    (slaughtered a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rava» = true ∧
     (words.drop 60).take 6 = ["איכא", "פסח", "שני", "דלא", "אתי", "בכנופיא"]) ∧
    (inAssembly s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PaschalOfferingForOneAlone
