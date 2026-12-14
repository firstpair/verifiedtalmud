import VerifiedTalmud.Catalog
/-! 100a:3–4. The flags record that they are Alexandrians and that they are called Babylonians. The flags record that they are Alexandrians and that Babylonians are hated. -/
namespace Talmud.AlexandriansCalledBabylonians
open Catalog

def paragraph3 : List String := ["חל", "יום", "הכיפורים", "להיות", "בשבת", "[וכו']:", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "לא", "בבליים", "הם", "אלא", "אלכסנדריים", "הם", "ומתוך", "ששונאין", "את", "בבליים", "קורין", "אותם", "על", "שם", "בבליים"]
def paragraph4 : List String := ["תניא", "נמי", "הכי", "ר'", "יוסי", "אומר", "לא", "בבליים", "הם", "אלא", "אלכסנדריים", "הם", "ומתוך", "ששונאין", "את", "בבליים", "קוראין", "אותן", "על", "שם", "בבליים", "אמר", "לו", "ר'", "יהודה", "תנוח", "דעתך", "שהנחת", "דעתי:"]

def words : List String := paragraph3 ++ paragraph4
abbrev actuallyBabylonian (alexandrian named : Bool) := named && !alexandrian
abbrev renamed (alexandrian hated : Bool) := alexandrian && hated

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 6).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 4 = ["אמר", "ר'", "יוחנן", "לא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 4 = ["ר'", "יוסי", "אומר", "לא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 50).take 4 = ["אמר", "לו", "ר'", "יהודה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 6 = ["לא", "בבליים", "הם", "אלא", "אלכסנדריים", "הם"]) ∧
    (actuallyBabylonian true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a h : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 6 = ["ומתוך", "ששונאין", "את", "בבליים", "קוראין", "אותן"]) ∧
    (renamed a h = true ↔ a = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

end Talmud.AlexandriansCalledBabylonians
