import VerifiedTalmud.Catalog
/-! 86a:1. Rabbi Yishmael son of Rabbi Yose gives equal counts of ships and towns. Together they number two thousand items, with no assumption about monetary value. Equal counts and the combined total recover the thousand in each category independently of the earlier monetary description. -/
namespace Talmud.ShipsAndTownsInEqualNumber
open Catalog

def words : List String := ["פנו", "מקום", "לבן", "מאתים", "מנה", "אמר", "לפניו", "רבי", "ישמעאל", "ברבי", "יוסי", "רבי", "אביו", "של", "זה", "יש", "לו", "אלף", "ספינות", "בים", "וכנגדן", "אלף", "עיירות", "ביבשה", "אמר", "לו", "לכשתגיע", "אצל", "אביו", "אמור", "לו", "אל", "תשגרהו", "בכלים", "הללו", "לפני"]

def holdings (ships towns : Nat) := ships = 1000 ∧ towns = ships

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 7).take 4 = ["רבי", "ישמעאל", "ברבי", "יוסי"]) else
  false

theorem textualCase (s t : Nat) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 17).take 7 = ["אלף", "ספינות", "בים", "וכנגדן", "אלף", "עיירות", "ביבשה"]) ∧
    (holdings s t → s + t = 2000) := by
  refine ⟨by decide, ?_⟩
  unfold holdings
  omega

theorem consequence (s t : Nat) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 17).take 7 = ["אלף", "ספינות", "בים", "וכנגדן", "אלף", "עיירות", "ביבשה"]) ∧
    (s = t → s + t = 2000 → holdings s t) := by
  refine ⟨by decide, ?_⟩
  unfold holdings
  omega

end Talmud.ShipsAndTownsInEqualNumber
