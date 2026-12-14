import VerifiedTalmud.Catalog
/-! 13b:20–21. A metal pouch; the second flag marks that the metal does not absorb, so a drop of semen would be seen. The tanna Rabbi Elazar is not identified and is not named. Copper does not absorb liquid, as Rabbi Yehuda treats hyssop stalks as if they were copper; the first flag marks the metal pouch. -/
namespace Talmud.ImbecilePriestAndTheCopperPouch
open Catalog

def paragraph20 : List String := ["תנא", "משום", "רבי", "אלעזר", "אמרו", "עושין", "לו", "כיס", "של", "מתכת"]
def paragraph21 : List String := ["אמר", "אביי", "ושל", "נחשת", "כדתניא", "רבי", "יהודה", "אומר", "רואין", "אותן", "גבעולין", "של", "אזוב", "כאילו", "הן", "של", "נחשת"]

def words : List String := paragraph20 ++ paragraph21
abbrev pouchWorks (metal nonAbsorbent : Bool) := metal && nonAbsorbent

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 3 = ["אמר", "אביי", "ושל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 4 = ["רבי", "יהודה", "אומר", "רואין"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["עושין", "לו", "כיס", "של", "מתכת"]) ∧
    (pouchWorks true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 4 = ["כאילו", "הן", "של", "נחשת"]) ∧
    (pouchWorks m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ImbecilePriestAndTheCopperPouch
