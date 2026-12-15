import VerifiedTalmud.Catalog
/-! 16a:2. The first flag marks that their weapons are spent, the second that they then kill with the shields. On this view they kill with the shields once their weapons are spent, so selling is forbidden; those who permit hold that they flee. The first flag marks that the halakha follows “some say”, the second that shields are used to kill. The halakha follows “some say”, so selling shields is permitted. -/
namespace Talmud.ShieldsSoldWhenTheyFlee
open Catalog

def words : List String := ["איכא", "דאמרי", "תריסין", "היינו", "טעמא", "דלא", "דכי", "שלים", "זינייהו", "קטלי", "בגוייהו", "ויש", "אומרים", "מוכרים", "להם", "תריסין", "דכי", "שלים", "זינייהו", "מערק", "ערקי", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "הלכה", "כיש", "אומרים"]

abbrev maySellShields (weaponsDone killWithShield : Bool) : Bool := !(weaponsDone && killWithShield)
abbrev permittedInPractice (halakhaSomeSay dangerous : Bool) : Bool := halakhaSomeSay || !dangerous

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 22).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 25).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 6).take 5 = ["דכי", "שלים", "זינייהו", "קטלי", "בגוייהו"]) ∧
    (maySellShields true true = false ∧ maySellShields false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 28).take 3 = ["הלכה", "כיש", "אומרים"]) ∧
    (permittedInPractice true d = true ∧ permittedInPractice false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShieldsSoldWhenTheyFlee
