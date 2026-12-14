import VerifiedTalmud.Catalog
/-! 19b:7. Saul gives Merab to Adriel although she had been promised to David. The condition is one hundred. David goes and brings them. -/
namespace Talmud.MerabGivenToAdriel
open Catalog

def words : List String := ["אזל", "יהבה", "לעדריאל", "דכתיב", "(שמואל", "א", "יח,", "יט)", "ויהי", "בעת", "תת", "את", "מירב", "בת", "שאול", "לדוד", "וגו'", "א\"ל", "אי", "בעית", "דאתן", "לך", "מיכל", "זיל", "אייתי", "לי", "מאה", "ערלות", "פלשתים", "אזל", "אייתי", "ליה", "א\"ל", "מלוה", "ופרוטה", "אית", "לך", "גבאי"]

abbrev givenTo (p : Person) : Option Person := if p = «merab» then some «adriel» else none

def inPassage (p : Person) : Bool :=
  if p = «merab» then decide ((words.drop 12).take 1 = ["מירב"]) else
  if p = «adriel» then decide ((words.drop 2).take 1 = ["לעדריאל"]) else
  if p = «king-saul» then decide ((words.drop 14).take 1 = ["שאול"]) else
  if p = «king-david» then decide ((words.drop 15).take 1 = ["לדוד"]) else
  if p = «mikhal» then decide ((words.drop 22).take 1 = ["מיכל"]) else
  false

theorem textualCase  :
    (inPassage «merab» = true ∧
     inPassage «adriel» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «king-david» = true ∧
     inPassage «mikhal» = true ∧
     (words.drop 0).take 3 = ["אזל", "יהבה", "לעדריאל"]) ∧
    (givenTo «merab» = some «adriel») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (required brought : Nat) :
    (inPassage «merab» = true ∧
     inPassage «adriel» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «king-david» = true ∧
     inPassage «mikhal» = true ∧
     (words.drop 26).take 3 = ["מאה", "ערלות", "פלשתים"]) ∧
    (required = 100 → brought = 100 → required ≤ brought) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MerabGivenToAdriel
