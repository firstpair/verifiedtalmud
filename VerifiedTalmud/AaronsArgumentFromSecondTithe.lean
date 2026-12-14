import VerifiedTalmud.Catalog
/-! 101a:16–18. The second flag is an explicit command to eat while in acute mourning, which Moses understood he had given for the day itself. If the command reached only the night, then by day it is forbidden a fortiori from second tithe; Moses conceded at once. Aaron is not named in these paragraphs. -/
namespace Talmud.AaronsArgumentFromSecondTithe
open Catalog

def paragraph16 : List String := ["אמר", "לו", "ואי", "הן", "לא", "הובא", "את", "דמה", "ובקודש", "היתה", "אכול", "תאכלו", "אותה", "בקודש", "כאשר", "צויתי", "באנינות", "יאכלוה"]
def paragraph17 : List String := ["אמר", "לו", "שמא", "לא", "שמעת", "אלא", "בלילה", "דאי", "ביום", "ק\"ו", "ממעשר", "הקל", "ומה", "מעשר", "הקל", "אמרה", "תורה", "(דברים", "כו,", "יד)", "לא", "אכלתי", "באוני", "ממנו", "קודש", "חמור", "לא", "כל", "שכן"]
def paragraph18 : List String := ["מיד", "וישמע", "משה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev mayEatInAninut (atNight explicitCommand : Bool) := atNight || explicitCommand

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 49).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 14).take 4 = ["כאשר", "צויתי", "באנינות", "יאכלוה"]) ∧
    (mayEatInAninut false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 20).take 5 = ["שמא", "לא", "שמעת", "אלא", "בלילה"]) ∧
    (mayEatInAninut false false = false ∧ mayEatInAninut true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AaronsArgumentFromSecondTithe
